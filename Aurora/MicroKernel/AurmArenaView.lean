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

end Aurora.MicroKernel.AuroracMicro

end
