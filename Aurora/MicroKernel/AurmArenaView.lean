module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.MicroKernel.AurmArena
public import Aurora.Core.JudgeSpec.ArenaView

/-!
# The wire arena and the interning arena

Wire nodes are interning-arena nodes. On kernel nodes the lowering of
`AurmLower` is the one-layer read of `HomoiconicArena`, so the `CamArena` the
verifier builds is the view of the arena the node array denotes, and in a
bundle that also carries extension nodes it agrees with every read of the
interning arena.
-/

public section

open Aurora.Core Aurora.Core.ABT Aurora.Core.Judge Aurora.Proof.PresSquares
namespace Aurora.MicroKernel.AuroracMicro

theorem KidsAt.read {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)} {K : ScopedKids ks}
    (h : KidsAt ts ks kids K) :
    HomoiconicArena.readKids (fun j => ts[j]?) ks kids = some K := by
  induction h with
  | nil => rfl
  | cons hk _ ih => exact HomoiconicArena.readKids_cons_eq_some.mpr ⟨rfl, _, _, hk, ih, rfl⟩

/-- On a kernel node the wire lowering is the Core one-layer read, and the node is well scoped. -/
theorem NodeAt.reads {ts : Array ABT} {nd : AurmCamNode} {t : ABT} {i : Nat} (h : NodeAt ts nd t)
    (k : HomoiconicArena.isKernelNode nd = true) (back : ∀ e ∈ camKids nd, e.2 < i) :
    HomoiconicArena.ScopedBelow i nd ∧ HomoiconicArena.ReadsNode (fun j => ts[j]?) nd t := by
  cases h with
  | var n => exact ⟨trivial, .var n⟩
  | hid n => cases k
  | plain op hk => exact ⟨⟨hk.scopes, back⟩, .op op hk.read⟩
  | ext op kids w hid hp hk =>
    rcases (HomoiconicArena.isKernelNode_iff _).mp k with ⟨n, e⟩ | ⟨op', refs, e⟩
    · cases e
    · cases e
      simp [plainOp?] at hp

/-- A wire arena of kernel nodes that the kernel accepts is the node array of a valid
interning arena, and the kernel's CamArena is the view of that arena. -/
theorem toCamArena?_kernel {nodes : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? nodes = some a)
    (kernel : ∀ i (hi : i < nodes.size), HomoiconicArena.isKernelNode nodes[i] = true)
    (cap : nodes.size < 2147483648) :
    ∃ K : KernelArena, K.arena = HomoiconicArena.ofNodes nodes ∧ K.arena.nodes = nodes ∧
      ∀ i, arenaGet? a i = arenaGet? K.cam i := by
  obtain ⟨ts, rb, _, get⟩ := toCamArena?_readback ha
  obtain ⟨K, e₁, e₂, view⟩ := cam_ofNodes_eq_table nodes ts rb.size cap
    (fun i nd h => by
      obtain ⟨t, ht, here, back⟩ := rb.node i nd h
      obtain ⟨lt, eq⟩ := Array.getElem?_eq_some_iff.mp h
      obtain ⟨sc, reads⟩ := here.reads (i := i) (eq ▸ kernel i lt) back
      exact ⟨sc, t, ht, reads⟩)
    (fun i j t hi hj => by
      have gi : arenaGet? a i = some t := (get i).trans hi
      have gj : arenaGet? a j = some t := (get j).trans hj
      unfold arenaGet? at gi gj
      split at gi
      · split at gj
        · exact congrArg Fin.val (a.noDupNodes ⟨i, _⟩ ⟨j, _⟩
            ((Option.some.inj gi).trans (Option.some.inj gj).symm))
        · cases gj
      · cases gi)
  exact ⟨K, e₁, e₂, fun i => (get i).trans (view i).symm⟩

/-- In a mixed bundle, every handle the interning arena reads as a kernel term holds that
term in the kernel's CamArena; extension and hidden nodes are unconstrained. -/
theorem toCamArena?_reads {A : HomoiconicArena} {a : CamArena}
    (ha : toCamArena? A.nodes = some a) (fuel i : Nat) (t : ABT)
    (h : A.readAt fuel i = some t) : arenaGet? a i = some t := by
  obtain ⟨ts, rb, _, get⟩ := toCamArena?_readback ha
  rw [get]
  refine HomoiconicArena.readAt_table (fun i nd hn k => ?_) fuel i t h
  obtain ⟨u, hu, here, back⟩ := rb.node i nd hn
  exact ⟨u, hu, (here.reads (i := i) k back).2⟩

/-! ## Which node arrays are arenas

The converse of `toCamArena?_spec`: a producer that knows its nodes fit, are
scoped and are pairwise distinct obtains the arena without running the check. -/

theorem lowerKids_total {ts : Array ABT} : ∀ (ks : List Nat) (kids : List (Nat × Nat)),
    kids.map Prod.fst = ks → (∀ e ∈ kids, e.2 < ts.size) → ∃ K, lowerKids ts ks kids = some K
  | [], [], _, _ => ⟨.nil, rfl⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | k :: ks, (b, h) :: rest, e, lt => by
    injection e with e₁ e₂
    cases e₁
    obtain ⟨K, hK⟩ := lowerKids_total ks rest e₂ (fun e he => lt e (List.mem_cons_of_mem _ he))
    have inside : h < ts.size := lt (b, h) List.mem_cons_self
    have here : ts[h]? = some ts[h] := Array.getElem?_eq_getElem inside
    refine ⟨.cons b ts[h] K, ?_⟩
    simp only [lowerKids, here, hK, guard, beq_self_eq_true, ↓reduceIte]
    rfl

theorem lowerNode_total {ts : Array ABT} {nd : AurmCamNode}
    (edges : HomoiconicArena.ScopedBelow ts.size nd) : ∃ t, lowerNode ts nd = some t := by
  cases nd with
  | bvar i hid => exact ⟨_, rfl⟩
  | opNode op kids w hid =>
    unfold lowerNode
    split
    · exact ⟨_, rfl⟩
    · rename_i op' kids' e
      cases e
      obtain ⟨K, hK⟩ := lowerKids_total op'.valence kids edges.1 edges.2
      exact ⟨.node op' K, by simp [hK]⟩
    · rename_i e
      cases e
      obtain ⟨K, hK⟩ := lowerKids_total _ kids rfl edges.2
      exact ⟨_, by simp [hK]; rfl⟩

theorem lowerTerms_total {nodes : Array AurmCamNode}
    (edges : ∀ i nd, nodes[i]? = some nd → HomoiconicArena.ScopedBelow i nd) :
    ∃ ts, lowerTerms nodes = some ts := by
  have go : ∀ (rest : List AurmCamNode) (acc : Array ABT),
      (∀ k nd, rest[k]? = some nd → HomoiconicArena.ScopedBelow (acc.size + k) nd) →
      ∃ ts, rest.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) acc = some ts := by
    intro rest
    induction rest with
    | nil => intro acc _; exact ⟨acc, rfl⟩
    | cons nd rest ih =>
      intro acc h
      obtain ⟨t, ht⟩ := lowerNode_total (h 0 nd rfl)
      obtain ⟨ts, hts⟩ := ih (acc.push t) (fun k nd' hk => by
        rw [Array.size_push, Nat.add_assoc, Nat.add_comm 1 k]
        exact h (k+1) nd' hk)
      refine ⟨ts, ?_⟩
      rw [List.foldlM_cons]
      simp only [ht, Bind.bind, Option.bind, Pure.pure]
      exact hts
  obtain ⟨ts, hts⟩ := go nodes.toList #[] (fun k nd hk => by
    rw [show (#[] : Array ABT).size + k = k from Nat.zero_add k]
    exact edges k nd (by rw [← Array.getElem?_toList]; exact hk))
  refine ⟨ts, ?_⟩
  unfold lowerTerms
  rw [← Array.foldlM_toList]
  exact hts

theorem toCamArena?_lowered {nodes : Array AurmCamNode} {ts : Array ABT}
    (lowered : lowerTerms nodes = some ts) (fits : ∀ nd ∈ nodes, camFits nd = true)
    (unique : ∀ (i j : Nat) (nd : AurmCamNode), nodes[i]? = some nd → nodes[j]? = some nd → i = j) :
    ∃ a, toCamArena? nodes = some a := by
  have ok : (nodes.toList.all camFits && nodesDistinct nodes) = true := by
    rw [nodesDistinct_of unique, Bool.and_true]
    exact List.all_eq_true.mpr (fun nd h => fits nd (Array.mem_def.mpr h))
  unfold toCamArena?
  split
  · rename_i none
    rw [lowered] at none
    cases none
  · rw [dite_eq_left ok]
    exact ⟨_, rfl⟩

/-- Fitting, scoped and pairwise distinct nodes are an arena. -/
theorem toCamArena?_total {nodes : Array AurmCamNode}
    (fits : ∀ nd ∈ nodes, camFits nd = true)
    (edges : ∀ i nd, nodes[i]? = some nd → HomoiconicArena.ScopedBelow i nd)
    (unique : ∀ (i j : Nat) (nd : AurmCamNode), nodes[i]? = some nd → nodes[j]? = some nd → i = j) :
    ∃ a, toCamArena? nodes = some a := by
  obtain ⟨ts, hts⟩ := lowerTerms_total edges
  exact toCamArena?_lowered hts fits unique

/-- Boolean replay needs only the scope and record checks. Exact term
clients then build the shared readback table once, when checking the goal. -/
@[expose] def isCamArenaNodesFast (nodes : Array AurmCamNode) : Bool :=
  nodes.toList.all camFits &&
    Nat.all nodes.size (fun i hi => camNodeChildrenLt i nodes[i]) &&
    nodesDistinct nodes

@[csimp] theorem isCamArenaNodes_csimp : isCamArenaNodes = isCamArenaNodesFast := by
  funext nodes
  apply Bool.eq_iff_iff.mpr
  simp only [isCamArenaNodes, isCamArenaNodesFast, Bool.and_eq_true,
    Option.isSome_iff_exists, Nat.all_eq_finRange_all, List.all_eq_true, List.mem_finRange,
    true_implies, Fin.forall_iff, camNodeChildrenLt, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨ts, lowered⟩, fits⟩, distinct⟩
    refine ⟨⟨fits, ?_⟩, distinct⟩
    intro i hi
    obtain ⟨_, _, _, back⟩ := (lowerTerms_readback lowered).node i nodes[i]
      (Array.getElem?_eq_getElem hi)
    exact back
  · rintro ⟨⟨fits, back⟩, distinct⟩
    refine ⟨⟨lowerTerms_total ?_, fits⟩, distinct⟩
    intro i nd h
    obtain ⟨hi, eq⟩ := Array.getElem?_eq_some_iff.mp h
    have edges := back i hi
    rw [eq] at edges
    have valid := fits nd (Array.mem_def.mp (Array.mem_iff_getElem?.mpr ⟨i, h⟩))
    cases nd with
    | bvar => trivial
    | opNode op kids w hidden =>
      simp only [camFits, Bool.and_eq_true, beq_iff_eq] at valid
      exact ⟨valid.2.2.symm, edges⟩

private theorem lower_keeps {i : Nat} {t : ABT} : ∀ (rest : List AurmCamNode) (xs ys : Array ABT),
    xs[i]? = some t →
    rest.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) xs = some ys → ys[i]? = some t
  | [], _, _, here, run => by cases run; exact here
  | nd :: rest, xs, ys, here, run => by
    rw [List.foldlM_cons] at run
    cases h : lowerNode xs nd with
    | none => simp only [h, Bind.bind, Option.bind] at run; cases run
    | some u =>
      simp only [h, Bind.bind, Option.bind, Pure.pure] at run
      exact lower_keeps rest (xs.push u) ys (push_ext xs u i t here) run

/-- **A prefix of an arena is an arena, with the same terms.** Nodes added
after a public prefix change nothing about what the prefix denotes. -/
theorem toCamArena?_prefix {pre extra : Array AurmCamNode} {a : CamArena}
    (ha : toCamArena? (pre ++ extra) = some a) :
    ∃ a₀, toCamArena? pre = some a₀ ∧ ∀ i < pre.size, arenaGet? a₀ i = arenaGet? a i := by
  obtain ⟨ts, lowered, fits, distinct, _, get⟩ := toCamArena?_spec ha
  have here {i : Nat} (h : i < pre.size) : (pre ++ extra)[i]? = pre[i]? :=
    Array.getElem?_append_left h
  unfold lowerTerms at lowered
  rw [Array.foldlM_append] at lowered
  cases hp : pre.foldlM (fun ts nd => do return ts.push (← lowerNode ts nd)) #[] with
  | none => rw [hp] at lowered; cases lowered
  | some us =>
    rw [hp] at lowered
    simp only [Bind.bind, Option.bind, ← Array.foldlM_toList] at lowered
    obtain ⟨a₀, h₀⟩ := toCamArena?_lowered (nodes := pre) (ts := us) hp
      (fun nd m => List.all_eq_true.mp fits nd
        (Array.mem_def.mp (Array.mem_append_left extra m)))
      (fun i j nd hi hj => by
        obtain ⟨hli, _⟩ := Array.getElem?_eq_some_iff.mp hi
        obtain ⟨hlj, _⟩ := Array.getElem?_eq_some_iff.mp hj
        exact nodesDistinct_spec distinct ((here hli).trans hi) ((here hlj).trans hj))
    refine ⟨a₀, h₀, fun i hi => ?_⟩
    obtain ⟨us', lowered', _, _, _, get₀⟩ := toCamArena?_spec h₀
    have same : us' = us := Option.some.inj (lowered'.symm.trans hp)
    have size := (lowerTerms_readback hp).size
    have inside : i < us.size := by rw [size]; exact hi
    have at_ : us[i]? = some us[i] := Array.getElem?_eq_getElem inside
    rw [get₀, get, same, at_]
    exact (lower_keeps extra.toList us ts at_ lowered).symm

end Aurora.MicroKernel.AuroracMicro

end
