module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Meta.Stage
public import Aurora.Meta.ContextualFold

/-!
# Environments for the intuitionistic and linear contexts
-/

public section

-- Use direct eliminators, avoiding the dependency of sparse dispatch on Nat.land.
set_option backward.match.sparseCases false

namespace Aurora.Meta.HigherOrderNbe

open Aurora.Core
open Aurora.Core.Syntax
open Aurora.Proof.MBP
open Aurora.Meta.Stage
open Aurora.Meta.ContextualDeLaM


/-! ## 1. Wood (TYPES 2025) LNL Adjoint Meta-Modalities (`F`/`G`) & Separated `IntEnv` / `LinEnv` -/

/-- In the two-zone representation a purely intuitionistic world is
(Φ, []). F checks the linear zone and G restricts a family to that zone. -/
structure WoodMetaF {Sig : AlgSig} (T : IntCtx Sig → Type)
    (Φ : IntCtx Sig) (Γ : LinCtx Sig) where
  pure : Γ = []
  val : T Φ

structure WoodMetaG {Sig : AlgSig} (U : IntCtx Sig → LinCtx Sig → Type)
    (Φ : IntCtx Sig) where
  locked : U Φ []

abbrev IntEnv {Sig : AlgSig}
    (ValI : IntCtx Sig → Ty Sig → SecrecyLabel → Type)
    (Θ Λ : IntCtx Sig) : Type :=
  ∀ {ty : Ty Sig} {sec : SecrecyLabel}, PhiVar Λ ty sec → ValI Θ ty sec

abbrev PhiLift {Sig : AlgSig} (Φ Φ' : IntCtx Sig) : Type :=
  IntEnv (fun Ψ ty sec => PhiVar Ψ ty sec) Φ' Φ

section Wood
variable {Sig : AlgSig} {Θ Φ Λ : IntCtx Sig} {Γ Δ L R : LinCtx Sig}
  {I : IntCtx Sig → Ty Sig → SecrecyLabel → Type}
  {V : LinCtx Sig → BindEntry Sig → Type}

@[expose] def intEnvDup (ρ : IntEnv I Θ Λ) : IntEnv I Θ Λ × IntEnv I Θ Λ := (ρ, ρ)

/-- Wood Def. 4. The source is (Θ, Γ) and the target is (Λ, Δ).
An int entry may be used at every allowed secrecy weakening. Its empty
linear demand is the separating unit. The first linear entry uses its
whole source without introducing a fictitious padded empty substitution. -/
inductive LinEnv (I : IntCtx Sig → Ty Sig → SecrecyLabel → Type)
    (V : LinCtx Sig → BindEntry Sig → Type) (Θ : IntCtx Sig) :
    LinCtx Sig → IntCtx Sig → LinCtx Sig → Type where
  | nil : LinEnv I V Θ [] [] []
  | oneLin {Γ e} (v : V Γ e) : LinEnv I V Θ Γ [] [e]
  | consLin {Γ₁ Γ₂ Γ Λ Δ e} (sp : SplitCtx Γ₁ Γ₂ Γ)
      (rest : LinEnv I V Θ Γ₁ Λ Δ) (v : V Γ₂ e) : LinEnv I V Θ Γ Λ (e :: Δ)
  | consInt {Γ Λ Δ a} {s : SecrecyLabel}
      (rest : LinEnv I V Θ Γ Λ Δ)
      (v : WoodMetaF (fun Ψ => ∀ {u}, s.le u = true → I Ψ a u) Θ []) :
      LinEnv I V Θ Γ ((a,s) :: Λ) Δ

@[expose] def toIntEnv : {Γ : LinCtx Sig} → {Λ : IntCtx Sig} →
    LinEnv I V Θ Γ Λ [] → WoodMetaF (fun Ψ => IntEnv I Ψ Λ) Θ Γ
  | _, _, .nil => ⟨rfl, fun v => nomatch v⟩
  | _, _, .consInt rest x =>
    let tail := toIntEnv rest
    ⟨tail.pure, fun
      | .here h => x.val h
      | .there v => tail.val v⟩

/-- Lemma 5, with the open position on the target of the linear environment. -/
@[expose] def wood_lemma5_G_to_F
    (ρ : WoodMetaG (fun Ψ Ξ => LinEnv I V Θ Γ Ψ Ξ) Λ) :
    WoodMetaF (fun Ψ => IntEnv I Ψ Λ) Θ Γ :=
  toIntEnv ρ.locked

@[expose] def toLinEnv : (Λ : IntCtx Sig) → IntEnv I Θ Λ → LinEnv I V Θ [] Λ []
  | [], _ => .nil
  | (_,_) :: Λ, ρ =>
    .consInt (toLinEnv Λ (fun v => ρ (.there v))) ⟨rfl, fun h => ρ (.here h)⟩

@[expose] def wood_lemma5_F_to_G
    (ρ : WoodMetaF (fun Ψ => IntEnv I Θ Ψ) Λ Δ) :
    WoodMetaG (fun Ψ Ξ => LinEnv I V Ψ Ξ Λ Δ) Θ :=
  ⟨ρ.pure.symm ▸ toLinEnv Λ ρ.val⟩

theorem wood_lemma5_lookup (V : LinCtx Sig → BindEntry Sig → Type)
    (ρ : IntEnv I Θ Λ) {a s} (v : PhiVar Λ a s) :
    (wood_lemma5_G_to_F (Γ := []) (Λ := Λ) (Θ := Θ) (I := I) (V := V) ⟨(wood_lemma5_F_to_G (V := V) (I := I)
      (Θ := Θ) (Λ := Λ) (Δ := []) ⟨rfl, ρ⟩).locked⟩).val v = ρ v := by
  induction v with
  | here => rfl
  | @there hd _ _ _ v ih => cases hd; exact ih (fun x => ρ (.there x))

/-- The empty-linear-target part of Lemma 6. -/
theorem wood_lemma6_unused (ρ : LinEnv I V Θ Γ Λ []) : Γ = [] := (toIntEnv ρ).pure

theorem wood_closure_lock_rejects_linExact (T : IntCtx Sig → Type) (a : Ty Sig)
    (s : SecrecyLabel) (w : WoodMetaF T Θ [⟨a,.linExact,s⟩]) : False := nomatch w.pure

theorem wood_closure_lock_rejects_uniq (T : IntCtx Sig → Type) (a : Ty Sig)
    (s : SecrecyLabel) (w : WoodMetaF T Θ (Γ ++ ⟨a,.uniq,s⟩ :: Δ)) : False := by
  cases Γ <;> cases w.pure

theorem wood_closure_lock_rejects_ticket (T : IntCtx Sig → Type) (a b : Ty Sig)
    (s : SecrecyLabel) (w : WoodMetaF T Θ (Γ ++ ⟨.coCut a b,.omega,s⟩ :: Δ)) : False := by
  cases Γ <;> cases w.pure

/-- Transpose a pair of source splits, checking the combined demands. -/
theorem interchangeGrade {a b c d x y z : FIPGrade}
    (h : x.add y ≠ .bot) (hz : FIPGrade.SubFIP (x.add y) z)
    (hx : FIPGrade.SubFIP (a.add b) x) (hy : FIPGrade.SubFIP (c.add d) y) :
    a.add c ≠ .bot ∧ b.add d ≠ .bot ∧ (a.add c).add (b.add d) ≠ .bot ∧
      FIPGrade.SubFIP ((a.add c).add (b.add d)) z := by
  have hs := (FIPGrade.add_mono (Or.inr hx) (Or.inr hy)).resolve_left h
  rw [FIPGrade.add_assoc, ← FIPGrade.add_assoc b, FIPGrade.add_comm b c,
    FIPGrade.add_assoc c, ← FIPGrade.add_assoc] at hs
  have hn : (a.add c).add (b.add d) ≠ .bot := by
    intro e
    rw [e] at hs
    apply h
    generalize x.add y = g at *
    cases g <;> first | rfl | cases hs
  refine ⟨fun e => hn (by rw [e]; rfl), fun e => hn ?_, hn, FIPGrade.sub_trans hs hz⟩
  rw [FIPGrade.add_comm, e]
  rfl

structure WoodSplit (A B : LinCtx Sig → Type) (Γ : LinCtx Sig) where
  left : LinCtx Sig
  right : LinCtx Sig
  split : SplitCtx left right Γ
  fst : A left
  snd : B right

@[expose] def interchange : {X Y A B C D Γ : LinCtx Sig} →
    SplitCtx X Y Γ → SplitCtx A B X → SplitCtx C D Y →
    WoodSplit (SplitCtx A C) (SplitCtx B D) Γ
  | _, _, _, _, _, _, _, .nil, .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, _, _, _, _, _, .cons h hz sp, .cons _ hx l, .cons _ hy r =>
    let g := interchangeGrade h hz hx hy
    let tail := interchange sp l r
    ⟨_ :: tail.left, _ :: tail.right, .cons g.2.2.1 g.2.2.2 tail.split,
     .cons g.1 (FIPGrade.sub_refl _) tail.fst, .cons g.2.1 (FIPGrade.sub_refl _) tail.snd⟩

/-- Wood Lemma 6. Unlike binary LNL, a graded slot can split into two
live demands. The interpretation of a single slot must support precisely
those grade splits. The environment distributes and recombines the sources. -/
@[expose] def wood_lemma6_split
    (splitVal : ∀ {X a s} {g l r : FIPGrade}, l.add r ≠ FIPGrade.bot → FIPGrade.SubFIP (l.add r) g →
      V X ⟨a,g,s⟩ → WoodSplit (fun Y => V Y ⟨a,l,s⟩) (fun Y => V Y ⟨a,r,s⟩) X) :
    {Γ : LinCtx Sig} → {Λ : IntCtx Sig} → {Δ L R : LinCtx Sig} →
    LinEnv I V Θ Γ Λ Δ → SplitCtx L R Δ →
    WoodSplit (fun X => LinEnv I V Θ X Λ L) (fun X => LinEnv I V Θ X Λ R) Γ
  | _, _, _, _, _, .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, _, _, _, .oneLin v, .cons h hs .nil =>
    let x := splitVal h hs v
    ⟨_, _, x.split, .oneLin x.fst, .oneLin x.snd⟩
  | _, _, _, _, _, .consInt rest v, sp =>
    let t := wood_lemma6_split splitVal rest sp
    ⟨_, _, t.split, .consInt t.fst v, .consInt t.snd v⟩
  | _, _, _, _, _, .consLin sp rest v, .cons h hs tail =>
    let t := wood_lemma6_split splitVal rest tail
    let x := splitVal h hs v
    let m := interchange sp t.split x.split
    ⟨_, _, m.split, .consLin m.fst t.fst x.fst, .consLin m.snd t.snd x.snd⟩

/-- Use the functional/inductive conversion to transport a contextual splice.
All label weakenings are preserved, including uses beneath binders. -/
@[expose] def woodRen (ρ : PhiRen Λ Θ) : PhiRen Λ Θ where
  var := (wood_lemma5_G_to_F (Γ := []) (Λ := Λ) (Θ := Θ)
    (I := fun Ψ a s => PhiVar Ψ a s) (V := fun Γ e => DeltaVar Γ e.ty e.sec) ⟨(wood_lemma5_F_to_G
    (V := fun Γ e => DeltaVar Γ e.ty e.sec)
    (I := fun Ψ a s => PhiVar Ψ a s) (Θ := Θ) (Λ := Λ) (Δ := []) ⟨rfl, ρ.var⟩).locked⟩).val
  pull := ρ.pull
  lookup := by
    intro a s v φ
    have hv := wood_lemma5_lookup (I := fun Ψ a s => PhiVar Ψ a s)
      (fun Γ e => DeltaVar Γ e.ty e.sec) (Θ := Θ) (Λ := Λ) ρ.var v
    exact (congrArg (lookupPhi φ) hv).trans (ρ.lookup v φ)

theorem woodRen_eq (ρ : PhiRen Λ Θ) : woodRen ρ = ρ := by
  apply PhiRen.ext
  · intro a s v
    exact wood_lemma5_lookup (I := fun Ψ a s => PhiVar Ψ a s)
      (fun Γ e => DeltaVar Γ e.ty e.sec) (Θ := Θ) (Λ := Λ) ρ.var v
  · intro φ
    rfl

/-- Singleton identity interpretation of a linear binding. -/
abbrev WoodSlot (Γ : LinCtx Sig) (e : BindEntry Sig) := PLift (Γ = [e])

@[expose] def woodSplitSlot {X : LinCtx Sig} {a s} {g l r : FIPGrade}
    (h : l.add r ≠ .bot) (sub : FIPGrade.SubFIP (l.add r) g) (v : WoodSlot X ⟨a,g,s⟩) :
    WoodSplit (fun Y => WoodSlot Y ⟨a,l,s⟩) (fun Y => WoodSlot Y ⟨a,r,s⟩) X :=
  v.down.symm ▸ ⟨_, _, .cons h sub .nil, ⟨rfl⟩, ⟨rfl⟩⟩

theorem wood_lemma6_split_witness :
    let x : BindEntry stdAlgSig := ⟨.word 64,.linExact,.pub⟩
    let z : BindEntry stdAlgSig := ⟨.word 64,.zero,.pub⟩
    let ρ : LinEnv (fun Ψ a s => PhiVar Ψ a s) WoodSlot [(.bool,.pub)] [x] [(.bool,.pub)] [x,z] :=
      .consInt (.consLin (Γ₁ := [z]) (Γ₂ := [x])
        (.cons (by decide) rfl .nil) (.oneLin ⟨rfl⟩) ⟨rfl⟩) ⟨rfl,fun h => .here h⟩
    let sp : SplitCtx [x,z] [z,z] [x,z] := .cons (by decide) rfl (.cons (by decide) rfl .nil)
    let pair := wood_lemma6_split woodSplitSlot ρ sp
    pair.left = [x] ∧ pair.right = [z] := by
  exact ⟨rfl,rfl⟩

end Wood

/-- Substructural `Δ` context with `k` physically-erased `.zero` slots above ONE live
non-droppable, non-duplicable `.linExact` 64-bit lease/journal token (`0` `.omega` grades!). -/
@[expose] def mkLinTokenDelta (Sig : AlgSig) : Nat → List (BindEntry Sig)
  | 0 => [⟨.word 64, .linExact, .pub⟩]
  | k + 1 => ⟨.word 64, .zero, .pub⟩ :: mkLinTokenDelta Sig k

/-- All-`.zero` shadow context matching the length of `mkLinTokenDelta Sig k`. -/
@[expose] def mkZeroTokenDelta (Sig : AlgSig) : Nat → List (BindEntry Sig)
  | 0 => [⟨.word 64, .zero, .pub⟩]
  | k + 1 => ⟨.word 64, .zero, .pub⟩ :: mkZeroTokenDelta Sig k

@[expose] def unusedZeroTokenDelta (Sig : AlgSig) :
    (k : Nat) → UnusedCtx (mkZeroTokenDelta Sig k)
  | 0 => .cons rfl .nil
  | k + 1 => .cons rfl (unusedZeroTokenDelta Sig k)

@[expose] def splitZeroZeroToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkZeroTokenDelta Sig k) (mkZeroTokenDelta Sig k) (mkZeroTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitZeroZeroToken Sig k)

@[expose] def splitZeroLinToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkZeroTokenDelta Sig k) (mkLinTokenDelta Sig k) (mkLinTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitZeroLinToken Sig k)

@[expose] def splitLinZeroToken (Sig : AlgSig) :
    (k : Nat) →
    SplitCtx (mkLinTokenDelta Sig k) (mkZeroTokenDelta Sig k) (mkLinTokenDelta Sig k)
  | 0 => .cons (by decide) (by decide) .nil
  | k + 1 => .cons (by decide) (by decide) (splitLinZeroToken Sig k)

/-- Exact-once linear variable consuming the live `.linExact` lease token at depth `k`. -/
@[expose] def linTokenDeltaVar (Sig : AlgSig) :
    (k : Nat) → DeltaVar (mkLinTokenDelta Sig k) (.word 64) .pub
  | 0 => .here (by decide) rfl .nil
  | k + 1 => .there rfl (linTokenDeltaVar Sig k)

/-- Runtime `DeltaEnv` for `mkLinTokenDelta Sig k` holding `k` erased `()` units and `lease : BitVec 64`. -/
@[expose] def mkLinTokenDeltaEnv (Sig : AlgSig) :
    (k : Nat) → BitVec 64 → DeltaEnv (mkLinTokenDelta Sig k)
  | 0, lease => .cons (mkEntryVal (ty := .word 64) (sec := .pub) .linExact lease) .nil
  | k + 1, lease =>
    .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) (mkLinTokenDeltaEnv Sig k lease)

@[expose] def mkZeroTokenDeltaEnv (Sig : AlgSig) :
    (k : Nat) → DeltaEnv (mkZeroTokenDelta Sig k)
  | 0 => .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) .nil
  | k + 1 =>
    .cons (mkEntryVal (ty := .word 64) (sec := .pub) .zero 0#64) (mkZeroTokenDeltaEnv Sig k)

/-- Deterministic `BitVec 64` `xor`/`add` rolling journal mixer. -/
@[expose] def journalMix64 (acc stepTag : BitVec 64) : BitVec 64 :=
  BitVec.add (evalBvBin .bitXor acc stepTag) 0x9e3779b97f4a7c15#64

theorem journalMix64_eq (acc stepTag : BitVec 64) :
    journalMix64 acc stepTag = BitVec.add (bvXor acc stepTag) 0x9e3779b97f4a7c15#64 := by
  rw [journalMix64, evalBvBin_bitXor]

end Aurora.Meta.HigherOrderNbe
