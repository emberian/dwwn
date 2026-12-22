module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

-- Reduce generated structural equality definitions during kernel replay.
import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmRoundtrip
public import Aurora.MicroKernel.AurmScope

/-!
# Reading wire nodes back as terms

A node array lowers to one term per handle. `Readback` states what the fold
establishes about its result without reference to the fold: every handle
holds the term its node denotes over the same array, and children come
strictly earlier. The handle-level checks reason from this relation only.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-! ## From the wire to a collision-checked CamArena -/

open Aurora.Proof.PresSquares

@[expose] def lowerKids (ts : Array ABT) : (ks : List Nat) → List (Nat × Nat) → Option (ScopedKids ks)
  | [], [] => some .nil
  | k :: ks, (b, h) :: rest => do
    guard (k == b)
    return .cons k (← ts[h]?) (← lowerKids ts ks rest)
  | _, _ => none

/-- Encode the complete header as a natural in a namespace outside all wire
constructor IDs. The leading one preserves zeros and length. -/
@[expose] def opaqueKey (nd : AurmCamNode) : Nat :=
  let (words, w, hid) := camFrame nd
  (w :: (if hid then 1 else 0) :: words).foldl
    (fun k x => k * 18446744073709551616 + x.toNat) 1

/-- Extensions use an ordinary closed constructor as their final, reflexive
child. Its identity contains all immediate fields. No scope carries a payload. -/
@[expose] def appendMarker (key : Nat) :
    {ks : List Nat} → ScopedKids ks → ScopedKids (ks ++ [0])
  | _, .nil => .cons 0 (.node (.Con key 0) .nil) .nil
  | _, .cons k t ts => .cons k t (appendMarker key ts)

/-- A unary constructor outside the wire ID range marks a secret variable.
Its child is still a variable, so lifting and substitution reach it. -/
@[expose] def hiddenVar (i : Nat) : ABT :=
  .node (.Con (UInt64.size) 1) (.cons 0 (.bvar i) .nil)

theorem hiddenVar_rename (i : Nat) (ξ : Nat → Nat) :
    ABT.rename ξ (hiddenVar i) = hiddenVar (ξ i) := by
  simp [hiddenVar, ABT.rename, renameKids, liftRen]

theorem hiddenVar_ne_public (i j : Nat) : hiddenVar i ≠ .bvar j := by
  intro h
  cases h

@[expose] def lowerNode (ts : Array ABT) (nd : AurmCamNode) : Option ABT := do
  match nd with
  | .bvar i hid => return if hid then hiddenVar i else .bvar i
  | .opNode (.kernel op) kids 1 false =>
    return .node op (← lowerKids ts op.valence kids)
  | .opNode _ kids _ _ =>
    let ks := kids.map Prod.fst
    let args ← lowerKids ts ks kids
    return .node (.Cocase (ks ++ [0])) (appendMarker (opaqueKey nd) args)

@[expose] def lowerTerms (nodes : Array AurmCamNode) : Option (Array ABT) :=
  nodes.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) #[]

/-- Check injectivity on the actual terms once, before using handle equality.
The witness is erased from executable code. -/
@[expose] def toCamArena? (nodes : Array AurmCamNode) : Option CamArena := do
  let some ts := lowerTerms nodes | none
  if ts.size ≠ nodes.size then return ← none
  if h : ∀ i j : Fin ts.size, i.val < j.val → ts[i.val]'i.isLt ≠ ts[j.val]'j.isLt then
    return ⟨ts.size, (fun i => ts[i.val]'i.isLt), by
      intro i j he
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
      · exact absurd he (h i j lt)
      · exact eq
      · exact absurd he.symm (h j i gt)⟩
  else none

@[expose] def decodeCamAt (nodes : Array AurmCamNode) (h : Nat) : Option ABT :=
  (toCamArena? nodes).bind fun a => arenaGet? a h

@[expose] def findEnvEntry (entries : Array AurmEnvEntry) (symId : Nat) : Option AurmEnvEntry :=
  entries.toList.find? (fun e => e.symId == symId)

@[expose] def AurmBundle.envAt (b : AurmBundle) (a : CamArena) : Aurora.Core.Judge.GlobalEnv :=
  fun id => do
    let e ← findEnvEntry b.envEntries id
    return (← arenaGet? a e.bodyH, e.envSealed)

@[expose] def AurmBundle.toGlobalEnv (b : AurmBundle) : Aurora.Core.Judge.GlobalEnv :=
  fun id => (toCamArena? b.camNodes).bind fun a => b.envAt a id

@[expose] def AurmBundle.toUnfoldSet (b : AurmBundle) : UnfoldSet :=
  fun id => ((findEnvEntry b.envEntries id).map (·.unfoldAllowed)).getD false


/-! ## Readback as a relation -/

/-- The children of a node read back, in order, with the binder count of each slot. -/
inductive KidsAt (ts : Array ABT) : (ks : List Nat) → List (Nat × Nat) → ScopedKids ks → Prop where
  | nil : KidsAt ts [] [] .nil
  | cons {k h : Nat} {ks : List Nat} {rest : List (Nat × Nat)} {t : ABT} {K : ScopedKids ks} :
      ts[h]? = some t → KidsAt ts ks rest K → KidsAt ts (k :: ks) ((k, h) :: rest) (.cons k t K)

/-- A node in ordinary kernel form: a kernel operator of unit weight that is not hidden. -/
@[expose] def plainOp? : AurmCamNode → Option KernelOp
  | .opNode (.kernel op) _ w hid => if w = 1 ∧ hid = false then some op else none
  | _ => none

/-- The term a node denotes over an array of already read terms. -/
inductive NodeAt (ts : Array ABT) : AurmCamNode → ABT → Prop where
  | var (i : Nat) : NodeAt ts (.bvar i false) (.bvar i)
  | hid (i : Nat) : NodeAt ts (.bvar i true) (hiddenVar i)
  | plain (op : KernelOp) {kids : List (Nat × Nat)} {K : ScopedKids op.valence} :
      KidsAt ts op.valence kids K → NodeAt ts (.opNode (.kernel op) kids 1 false) (.node op K)
  | ext (op : AuroraOp) (kids : List (Nat × Nat)) (w : UInt64) (hid : Bool)
      {ks : List Nat} {K : ScopedKids ks} :
      plainOp? (.opNode op kids w hid) = none → KidsAt ts ks kids K →
      NodeAt ts (.opNode op kids w hid)
        (.node (.Cocase (ks ++ [0])) (appendMarker (opaqueKey (.opNode op kids w hid)) K))

theorem KidsAt.scopes {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)}
    {K : ScopedKids ks} (h : KidsAt ts ks kids K) : kids.map Prod.fst = ks := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

theorem KidsAt.lt {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)}
    {K : ScopedKids ks} (h : KidsAt ts ks kids K) : ∀ e ∈ kids, e.2 < ts.size := by
  induction h with
  | nil => intro e he; cases he
  | cons hk _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (Array.getElem?_eq_some_iff.mp hk).choose
    · exact ih e he

theorem KidsAt.mono {ts ts' : Array ABT} (ext : ∀ (h : Nat) (t : ABT), ts[h]? = some t → ts'[h]? = some t)
    {ks : List Nat} {kids : List (Nat × Nat)} {K : ScopedKids ks} (h : KidsAt ts ks kids K) :
    KidsAt ts' ks kids K := by
  induction h with
  | nil => exact .nil
  | cons hk _ ih => exact .cons (ext _ _ hk) ih

theorem NodeAt.mono {ts ts' : Array ABT} (ext : ∀ (h : Nat) (t : ABT), ts[h]? = some t → ts'[h]? = some t)
    {nd : AurmCamNode} {t : ABT} (h : NodeAt ts nd t) : NodeAt ts' nd t := by
  cases h with
  | var i => exact .var i
  | hid i => exact .hid i
  | plain op hk => exact .plain op (hk.mono ext)
  | ext op kids w hid hp hk => exact .ext op kids w hid hp (hk.mono ext)

theorem NodeAt.lt {ts : Array ABT} {nd : AurmCamNode} {t : ABT} (h : NodeAt ts nd t) :
    ∀ e ∈ camKids nd, e.2 < ts.size := by
  cases h with
  | var i => intro e he; cases he
  | hid i => intro e he; cases he
  | plain op hk => exact hk.lt
  | ext op kids w hid hp hk => exact hk.lt

theorem lowerKids_some {ts : Array ABT} : (ks : List Nat) → (kids : List (Nat × Nat)) →
    (K : ScopedKids ks) → lowerKids ts ks kids = some K → KidsAt ts ks kids K
  | [], [], K, h => by
    simp only [lowerKids] at h
    cases Option.some.inj h
    exact .nil
  | k :: ks, (b, h) :: rest, K, hk => by
    simp only [lowerKids] at hk
    by_cases hb : k = b
    · subst hb
      cases ht : ts[h]? with
      | none => simp [ht, guard] at hk
      | some t =>
        cases hr : lowerKids ts ks rest with
        | none => simp [ht, hr, guard] at hk
        | some K' =>
          simp [ht, hr, guard] at hk
          subst hk
          exact .cons ht (lowerKids_some ks rest K' hr)
    · simp only [guard, beq_iff_eq, hb, ↓reduceIte] at hk
      cases hk
  | [], _ :: _, _, h => by simp [lowerKids] at h
  | _ :: _, [], _, h => by simp [lowerKids] at h

theorem lowerNode_some {ts : Array ABT} {nd : AurmCamNode} {t : ABT}
    (h : lowerNode ts nd = some t) : NodeAt ts nd t := by
  unfold lowerNode at h
  split at h
  · rename_i i hid
    simp only [Pure.pure, Option.some.injEq] at h
    subst h
    cases hid
    · exact .var i
    · exact .hid i
  · rename_i op kids
    cases hk : lowerKids ts op.valence kids with
    | none => simp [hk] at h
    | some K =>
      simp [hk] at h
      subst h
      exact .plain op (lowerKids_some _ _ _ hk)
  · rename_i op kids w hid hne
    cases hk : lowerKids ts (kids.map Prod.fst) kids with
    | none => simp [hk] at h
    | some K =>
      simp [hk] at h
      subst h
      refine .ext op kids w hid ?_ (lowerKids_some _ _ _ hk)
      cases op
      case kernel kop =>
        simp only [plainOp?]
        split
        · rename_i hc
          obtain ⟨rfl, rfl⟩ := hc
          exact (hne kop rfl rfl rfl).elim
        · rfl
      all_goals rfl

/-- What lowering establishes, stated on the result alone. -/
structure Readback (nodes : Array AurmCamNode) (ts : Array ABT) : Prop where
  size : ts.size = nodes.size
  node : ∀ i nd, nodes[i]? = some nd →
    ∃ t, ts[i]? = some t ∧ NodeAt ts nd t ∧ ∀ e ∈ camKids nd, e.2 < i

theorem Readback.empty : Readback #[] #[] :=
  ⟨rfl, by intro i nd h; simp at h⟩

theorem push_ext {α : Type} (xs : Array α) (x : α) :
    ∀ (h : Nat) (t : α), xs[h]? = some t → (xs.push x)[h]? = some t := by
  intro h t ht
  have lt := (Array.getElem?_eq_some_iff.mp ht).choose
  rw [Array.getElem?_push_lt lt]
  exact congrArg some (Array.getElem?_eq_some_iff.mp ht).choose_spec

theorem Readback.push {nodes : Array AurmCamNode} {ts : Array ABT} {nd : AurmCamNode} {t : ABT}
    (rb : Readback nodes ts) (h : lowerNode ts nd = some t) :
    Readback (nodes.push nd) (ts.push t) := by
  have here := lowerNode_some h
  refine ⟨by rw [Array.size_push, Array.size_push, rb.size], ?_⟩
  intro i nd' hi
  rw [Array.getElem?_push] at hi
  split at hi
  · rename_i heq
    cases Option.some.inj hi
    refine ⟨t, ?_, here.mono (push_ext ts t), ?_⟩
    · rw [heq, ← rb.size]
      exact Array.getElem?_push_size
    · intro e he
      rw [heq, ← rb.size]
      exact here.lt e he
  · obtain ⟨t', ht', hn, hl⟩ := rb.node i nd' hi
    exact ⟨t', push_ext ts t i t' ht', hn.mono (push_ext ts t), hl⟩

private theorem readback_fold {target : Array AurmCamNode} {ts : Array ABT} :
    (rest : List AurmCamNode) → (pre : Array AurmCamNode) → (acc : Array ABT) →
    pre.toList ++ rest = target.toList → Readback pre acc →
    rest.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) acc = some ts →
    Readback target ts
  | [], pre, acc, hl, rb, run => by
    cases run
    rw [List.append_nil] at hl
    cases Array.toList_inj.mp hl
    exact rb
  | nd :: rest, pre, acc, hl, rb, run => by
    rw [List.foldlM_cons] at run
    cases h : lowerNode acc nd with
    | none => simp only [h, Bind.bind, Option.bind] at run; cases run
    | some u =>
      simp only [h, Bind.bind, Option.bind, Pure.pure] at run
      refine readback_fold rest (pre.push nd) (acc.push u) ?_ (rb.push h) run
      rw [Array.toList_push, List.append_assoc]
      exact hl

theorem lowerTerms_readback {nodes : Array AurmCamNode} {ts : Array ABT}
    (h : lowerTerms nodes = some ts) : Readback nodes ts := by
  unfold lowerTerms at h
  rw [← Array.foldlM_toList] at h
  exact readback_fold nodes.toList #[] #[] rfl Readback.empty h

/-- The arena exposes exactly the lowered terms. -/
theorem toCamArena?_readback {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a) :
    ∃ ts, Readback nodes ts ∧ a.size = nodes.size ∧ ∀ i, arenaGet? a i = ts[i]? := by
  unfold toCamArena? at ha
  cases hl : lowerTerms nodes with
  | none => rw [hl] at ha; cases ha
  | some ts =>
    rw [hl] at ha
    dsimp only at ha
    split at ha
    · cases ha
    · rename_i hs
      split at ha
      · cases ha
        refine ⟨ts, lowerTerms_readback hl, Decidable.of_not_not hs, ?_⟩
        intro i
        unfold arenaGet?
        by_cases lt : i < ts.size
        · simp only [lt, ↓reduceDIte, Array.getElem?_eq_getElem lt]
        · simp only [lt, ↓reduceDIte]
          exact (Array.getElem?_eq_none (Nat.le_of_not_lt lt)).symm
      · cases ha

end Aurora.MicroKernel.AuroracMicro

end
