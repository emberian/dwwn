module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Gate.NoScar

/-!
# `Aurora.Core.ModesAndGrades` — 6-Point `SkewRig`, 4-Mode `(L ⇄ K) < M_0 < G`, & `CAL` Involution

Mechanizes the substructural resource algebra and modal geometry of `AuroraCore`:

1. **6-Point Fully-In-Place `SkewRig` (`FIPGrade`)**:
   Separates erased contemplative data (`zero`), in-place mutable sole-pointer uniqueness (`uniq`),
   borrow-capable single-read linearity (`lin`), non-derelictable exact-once protocol obligations
   (`linExact`, i.e. `lin_!` for `InFlightLease`, `SoonSlot`, and 1-shot `Resumption`s), shared
   immutable values (`omega`), and ill-moded error (`bot`).
   - `uniqueness_linearity_opposite`: `lin ⊑ omega ⊑ uniq`, while `uniq ⋢ omega` and `linExact ⋢ omega`.
   - `mul_skew_assoc` & `mul_not_assoc`: closure scaling is skew-associative and strictly
     non-associative at `(.omega, .uniq, .omega)`.
   - `closure_lock` & `exact_closure_lock`: many-shot `omega` closures statically reject both
     `uniq` cells and `linExact` obligations.

2. **Homoiconic 4-Mode Preorder (`AuroraMode`: `(L ⇄ K) < M0 < G`)**:
   Tracks structural rules, dependent-elimination permissions, and runtime information flow
   `CanFlowRuntime`, proving `ghost_no_downward_flow` (`G` never flows into `L`, `K`, or `M0`).

3. **`System D` / `CAL` Polarity & Sharing Discipline (`SysDPolarity`)**:
   Strict positive cells (`pos` / `+`), lazy virtual demands (`neg` / `-`), memoized shared DAG
   wires (`need` / `∧`), and zero-closure control join-points (`coneed` / `∨`), equipped with
   Classical Adjoint Logic (`CAL`) De Morgan involution `calDual`.
-/

public section

namespace Aurora.Core

/-! ## 1. The 6-Point Fully-In-Place Skew-Semiring (`FIPGrade`) -/

/-- Six-point resource grade separating sole-pointer uniqueness (`uniq`), borrow-capable
single-read linearity (`lin`), and non-derelictable exact-once obligations (`linExact` / `lin_!`). -/
inductive FIPGrade where
  /-- Contemplative / compile-time erased: occupies zero physical words. -/
  | zero
  /-- Unique: sole reference to a physical cell; supports destructive in-place reuse. -/
  | uniq
  /-- Borrow-capable linear: single read-only use, satisfied by `uniq` borrow or `omega` dereliction. -/
  | lin
  /-- Non-derelictable exact-once (`lin_!`): linear obligation (`InFlightLease`, `SoonSlot`, 1-shot
      `Resumption`) that forbids both `omega` dereliction and weakening/dropping. -/
  | linExact
  /-- Shared immutable: freely duplicable and droppable. -/
  | omega
  /-- Ill-moded demand: unsatisfiable error element. -/
  | bot
  deriving DecidableEq, Repr, Inhabited

namespace FIPGrade

/-- Sequential composition of two demands on the same variable.
Two `lin` borrows combine into `omega`, whereas neither `uniq` nor `linExact` tolerates a second use. -/
@[expose] def add (a b : FIPGrade) : FIPGrade :=
  match a with
  | .zero => b
  | .bot => .bot
  | .uniq =>
    match b with
    | .zero => .uniq
    | .uniq | .lin | .linExact | .omega | .bot => .bot
  | .linExact =>
    match b with
    | .zero => .linExact
    | .uniq | .lin | .linExact | .omega | .bot => .bot
  | .lin =>
    match b with
    | .zero => .lin
    | .lin | .omega => .omega
    | .uniq | .linExact | .bot => .bot
  | .omega =>
    match b with
    | .zero => .omega
    | .lin | .omega => .omega
    | .uniq | .linExact | .bot => .bot

/-- Closure scaling: the demand placed on a captured variable of grade `r` inside a closure or
continuation used at grade `q`.
- `zero` absorbs on both sides;
- 1-shot closures (`uniq`, `lin`, `linExact`) pass `r` through unchanged;
- many-shot closures (`omega`) trigger the closure lock (`bot`) on `uniq` and `linExact`. -/
@[expose] def mul (q r : FIPGrade) : FIPGrade :=
  match q with
  | .zero => .zero
  | .bot =>
    match r with
    | .zero => .zero
    | .uniq | .lin | .linExact | .omega | .bot => .bot
  | .uniq => r
  | .lin => r
  | .linExact => r
  | .omega =>
    match r with
    | .zero => .zero
    | .lin | .omega => .omega
    | .uniq | .linExact | .bot => .bot

instance : Add FIPGrade := ⟨add⟩
instance : Mul FIPGrade := ⟨mul⟩

/-- Decidable Boolean witness for `SubFIP demand supply` ("`supply` can satisfy `demand`").
On live grades, `uniq` sits at the top of a diamond over `{omega, linExact}`, both of which
supply single-use `lin`, while only `{zero, omega, uniq}` supply `zero` (weakening). -/
@[expose] def subB (demand supply : FIPGrade) : Bool :=
  match demand with
  | .zero =>
    match supply with
    | .zero | .omega | .uniq => true
    | .lin | .linExact | .bot => false
  | .lin =>
    match supply with
    | .lin | .linExact | .omega | .uniq => true
    | .zero | .bot => false
  | .linExact =>
    match supply with
    | .linExact | .uniq => true
    | .zero | .lin | .omega | .bot => false
  | .omega =>
    match supply with
    | .omega | .uniq => true
    | .zero | .lin | .linExact | .bot => false
  | .uniq =>
    match supply with
    | .uniq => true
    | .zero | .lin | .linExact | .omega | .bot => false
  | .bot =>
    match supply with
    | .bot => true
    | .zero | .uniq | .lin | .linExact | .omega => false

/-- `SubFIP demand supply`: a binding supplied at `supply` legally satisfies `demand`. -/
@[expose] def SubFIP (demand supply : FIPGrade) : Prop :=
  subB demand supply = true

instance instDecidableSubFIP (a b : FIPGrade) : Decidable (SubFIP a b) :=
  inferInstanceAs (Decidable (subB a b = true))

/-- Skew-semiring demand order: `a` demands at least as much as `b` (`bot` is bottom; on valid
grades, converse of `SubFIP`). -/
@[expose] def SkewLe (a b : FIPGrade) : Prop :=
  a = .bot ∨ SubFIP b a

instance instDecidableSkewLe (a b : FIPGrade) : Decidable (SkewLe a b) :=
  inferInstanceAs (Decidable (a = .bot ∨ subB b a = true))

/-- Physical word count of a field graded at `q` (`0` for `.zero`, `1` otherwise). -/
@[expose] def runtimeWords (q : FIPGrade) : Nat :=
  if q = .zero then 0 else 1

/-! ### Partial-Order Laws for `SubFIP` and `SkewLe` -/

theorem sub_refl (a : FIPGrade) : SubFIP a a := by
  cases a <;> decide

theorem sub_trans {a b c : FIPGrade} : SubFIP a b → SubFIP b c → SubFIP a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem sub_antisymm {a b : FIPGrade} : SubFIP a b → SubFIP b a → a = b := by
  cases a <;> cases b <;> decide

theorem skewLe_refl (a : FIPGrade) : SkewLe a a := by
  cases a <;> decide

theorem skewLe_trans {a b c : FIPGrade} : SkewLe a b → SkewLe b c → SkewLe a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem skewLe_antisymm {a b : FIPGrade} : SkewLe a b → SkewLe b a → a = b := by
  cases a <;> cases b <;> decide

theorem bot_skewLe (a : FIPGrade) : SkewLe .bot a :=
  Or.inl rfl

theorem skewLe_iff_supplies (a b : FIPGrade) :
    SkewLe a b ↔ ∀ s : FIPGrade, s ≠ .bot → SubFIP a s → SubFIP b s := by
  constructor
  · intro h s hs has
    revert h hs has
    cases a <;> cases b <;> cases s <;> decide
  · intro h
    have hz := h .zero (by decide)
    have hu := h .uniq (by decide)
    have hl := h .lin (by decide)
    have hle := h .linExact (by decide)
    have ho := h .omega (by decide)
    revert hz hu hl hle ho
    cases a <;> cases b <;> decide

/-! ### Opposite Coercions & Non-Derelictability of `linExact` -/

/-- Opposite directions around sharing (`omega`), plus strict non-derelictability of `linExact`:
- `omega` derelicts to borrow-capable `lin` (`SubFIP .lin .omega`),
- `uniq` freezes to shared `omega` at zero copy cost (`SubFIP .omega .uniq`),
- shared `omega` never coerces back into `uniq` (`¬ SubFIP .uniq .omega`),
- shared `omega` never derelicts into exact-once `linExact` (`¬ SubFIP .linExact .omega`). -/
theorem uniqueness_linearity_opposite :
    SubFIP .lin .omega ∧
    SubFIP .omega .uniq ∧
    ¬ SubFIP .uniq .omega ∧
    ¬ SubFIP .linExact .omega := by
  decide

/-- Exact-once `linExact` obligations can neither be silently dropped (`zero`) nor duplicated (`omega`). -/
theorem linExact_neither_droppable_nor_duplicable :
    ¬ SubFIP .zero .linExact ∧ ¬ SubFIP .omega .linExact ∧ SubFIP .lin .linExact := by
  decide

/-! ### Additive Monoid & Monotonicity Laws -/

@[simp] theorem zero_add (a : FIPGrade) : a.add .zero = a := by
  cases a <;> rfl

@[simp] theorem add_zero_left (a : FIPGrade) : FIPGrade.add .zero a = a := by
  cases a <;> rfl

theorem add_comm (a b : FIPGrade) : a.add b = b.add a := by
  cases a <;> cases b <;> rfl

theorem add_assoc (a b c : FIPGrade) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_mono {a₁ a₂ b₁ b₂ : FIPGrade} :
    SkewLe a₁ b₁ → SkewLe a₂ b₂ → SkewLe (a₁.add a₂) (b₁.add b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-! ### Multiplicative Skew-Associativity & The Closure Lock -/

@[simp] theorem zero_mul (a : FIPGrade) : FIPGrade.mul .zero a = .zero := rfl

@[simp] theorem mul_zero (a : FIPGrade) : a.mul .zero = .zero := by
  cases a <;> rfl

@[simp] theorem uniq_mul (a : FIPGrade) : FIPGrade.mul .uniq a = a := by
  cases a <;> rfl

@[simp] theorem lin_mul (a : FIPGrade) : FIPGrade.mul .lin a = a := by
  cases a <;> rfl

@[simp] theorem linExact_mul (a : FIPGrade) : FIPGrade.mul .linExact a = a := by
  cases a <;> rfl

/-- **The Closure Lock (`closure_lock`):**
Scaling a `uniq` cell by closure grade `q` produces `.bot` iff `q` is many-shot `.omega` or `.bot`. -/
theorem closure_lock (q : FIPGrade) :
    q.mul .uniq = .bot ↔ q = .omega ∨ q = .bot := by
  cases q <;> decide

/-- Exact-once `linExact` obligations obey the identical many-shot closure lock. -/
theorem exact_closure_lock (q : FIPGrade) :
    q.mul .linExact = .bot ↔ q = .omega ∨ q = .bot := by
  cases q <;> decide

/-- Closure scaling is monotone in the captured variable's grade. -/
theorem mul_mono_right (q : FIPGrade) {a b : FIPGrade} :
    SkewLe a b → SkewLe (q.mul a) (q.mul b) := by
  cases q <;> cases a <;> cases b <;> decide

/-- **Skew-Associativity (`mul_skew_assoc`):**
Re-associating closure scaling to the left only tightens resource demands (`(q · r) · s ≤ q · (r · s)`),
ensuring mode stability under β-reduction. -/
theorem mul_skew_assoc (q r s : FIPGrade) :
    SkewLe ((q.mul r).mul s) (q.mul (r.mul s)) := by
  cases q <;> cases r <;> cases s <;> decide

/-- **Sharpness Witness (`mul_not_assoc`):**
At `(.omega, .uniq, .omega)`, freezing a `uniq` capture inside a 1-shot wrapper *before* sharing
yields `.omega`, whereas sharing a closure that directly holds a `uniq` capture is `.bot`. -/
theorem mul_not_assoc :
    (FIPGrade.omega.mul .uniq).mul .omega = .bot ∧
    FIPGrade.omega.mul (FIPGrade.uniq.mul .omega) = .omega ∧
    (FIPGrade.omega.mul .uniq).mul .omega ≠ FIPGrade.omega.mul (FIPGrade.uniq.mul .omega) := by
  decide

/-- Away from the closure lock (`(q · r) · s ≠ .bot`), multiplication is strictly associative. -/
theorem mul_assoc_of_ne_bot {q r s : FIPGrade} (h : (q.mul r).mul s ≠ .bot) :
    (q.mul r).mul s = q.mul (r.mul s) := by
  revert h
  cases q <;> cases r <;> cases s <;> decide

theorem right_skew_distrib (q r s : FIPGrade) :
    SkewLe ((q.add r).mul s) ((q.mul s).add (r.mul s)) := by
  cases q <;> cases r <;> cases s <;> decide

theorem left_skew_distrib (q r s : FIPGrade) :
    SkewLe (q.mul (r.add s)) ((q.mul r).add (q.mul s)) := by
  cases q <;> cases r <;> cases s <;> decide

end FIPGrade

/-! ## 2. The Homoiconic 4-Mode Preorder (`(L ⇄ K) < M0 < G`) -/

/-- The four fixed modes of `AuroraCore` (collapsing infinite stage ladders via Level-0 self-levitation). -/
inductive AuroraMode where
  /-- `L`: Linear / `SkewRig` FIP / Unboxed Circuit Object Mode (closure-free, runtime-free). -/
  | L
  /-- `K`: Polarized Sequent Process & Protocol Mode (`λ̄μμ̃`, half-turns, `BiCTree` links). -/
  | K
  /-- `M0`: Homoiconic Intuitionistic Meta Mode (full dependent MLTT, NbE staging, `DeLaM` code). -/
  | M0
  /-- `G`: Classical & Probabilistic Ghost Mode (`Prop_G`, RBR live sets, UC games). -/
  | G
  deriving DecidableEq, Repr, Inhabited

namespace AuroraMode

/-- Structural weakening/contraction permissions per mode (`(leftW_C, rightW_C, allowsDepElim)`). -/
structure ModeCapabilities where
  leftWeakContract  : Bool
  rightMultiConcl   : Bool
  allowsDepElim     : Bool
  deriving DecidableEq, Repr

/-- Exact structural capability profile solving Herbelin's Fire Triangle:
- `L`: substructural left, single conclusion, contemplative-only index dependency;
- `K`: polarized processes with controlled multi-conclusion `Δ`, no direct dependent elimination;
- `M0`: intuitionistic `W_L, C_L` with single conclusion and full dependent elimination;
- `G`: full classical/probabilistic ghost logic (`W_L, C_L, W_R, C_R` + dependent elimination),
  isolated by `ghost_no_downward_flow`. -/
@[expose] def capabilities : AuroraMode → ModeCapabilities
  | .L  => { leftWeakContract := false, rightMultiConcl := false, allowsDepElim := false }
  | .K  => { leftWeakContract := false, rightMultiConcl := true,  allowsDepElim := false }
  | .M0 => { leftWeakContract := true,  rightMultiConcl := false, allowsDepElim := true  }
  | .G  => { leftWeakContract := true,  rightMultiConcl := true,  allowsDepElim := true  }

/-- Adjoint mode preorder `(L ⇄ K) < M0 < G`. -/
@[expose] def modeLe (a b : AuroraMode) : Bool :=
  match a with
  | .L => true
  | .K => true
  | .M0 =>
    match b with
    | .M0 | .G => true
    | .L | .K => false
  | .G =>
    match b with
    | .G => true
    | .L | .K | .M0 => false

theorem modeLe_refl (m : AuroraMode) : modeLe m m = true := by
  cases m <;> rfl

theorem modeLe_trans {a b c : AuroraMode} :
    modeLe a b = true → modeLe b c = true → modeLe a c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem lk_mutual_adjoint : modeLe .L .K = true ∧ modeLe .K .L = true :=
  ⟨rfl, rfl⟩

/-- Polarized object/process mode duality swapping `L ↔ K` and fixing `M0` and `G`. -/
@[expose] def lkDual : AuroraMode → AuroraMode
  | .L  => .K
  | .K  => .L
  | .M0 => .M0
  | .G  => .G

theorem lkDual_involutive (m : AuroraMode) : lkDual (lkDual m) = m := by
  cases m <;> rfl

/-- Whether runtime data or execution shifts (`↑` / `↓` / staging / thunk-force) may carry
information from `src` into `dst`.
`L`, `K`, and `M0` communicate via adjoint shifts (`↓^K_L ⊣ ↑^L_K`, `↓^{M0}_L ⊣ ↑^{M0}_L`,
`Force ↓^{M0}_K ⊣ Thunk ↑^{M0}_K`), and any mode may lift into `G` (`↑^G_{M0}`),
while **`G` has zero downward runtime eliminators** into `L`, `K`, or `M0`. -/
@[expose] def CanFlowRuntime (src dst : AuroraMode) : Bool :=
  match src with
  | .G =>
    match dst with
    | .G => true
    | .L | .K | .M0 => false
  | .L | .K | .M0 => true

/-- **No Downward Runtime Flow from Ghost Mode (`ghost_no_downward_flow`):**
No shift, staging pass, or cut can eliminate a mode-`G` ghost witness into `L`, `K`, or `M0`,
structurally preventing `Classical.choice` / `noncomputable` contagion on executable paths. -/
theorem ghost_no_downward_flow :
    ∀ m : AuroraMode, m ≠ .G → CanFlowRuntime .G m = false := by
  intro m hm
  cases m with
  | L | K | M0 => rfl
  | G => exact absurd rfl hm

/-- Transitive closure of `CanFlowRuntime` preserves ghost isolation. -/
theorem canFlowRuntime_trans {a b c : AuroraMode} :
    CanFlowRuntime a b = true → CanFlowRuntime b c = true → CanFlowRuntime a c = true := by
  cases a <;> cases b <;> cases c <;> decide

theorem ghost_isolated_transitively {m n : AuroraMode}
    (h₁ : CanFlowRuntime .G m = true) (h₂ : CanFlowRuntime m n = true) : n = .G := by
  have hGn : CanFlowRuntime .G n = true := canFlowRuntime_trans h₁ h₂
  cases n with
  | G => rfl
  | L | K | M0 => cases hGn

end AuroraMode

/-! ## 3. `System D` Four-Way Sharing Polarities & `CAL` De Morgan Involution -/

/-- Downen–Ariola `System D` / Hăvărneanu `CAL` evaluation & sharing polarities in `L ⇄ K`:
- `pos` (`+`): strict positive cell (`↓⁺` / `let_cell`, commits 1 trace cell, degree reset to 1);
- `neg` (`-`): lazy negative virtual wire (`↑⁻` / `let_virt`, 0 committed bits, symbolic `Aff_M`);
- `need` (`∧`): memoized call-by-need shared DAG wire (`↓_need` / `let_share`, evaluated once);
- `coneed` (`∨`): call-by-coneed control join-point (`↑_coneed` / `join`, zero-closure basic-block jump / mux). -/
inductive SysDPolarity where
  | pos
  | neg
  | need
  | coneed
  deriving DecidableEq, Repr, Inhabited

namespace SysDPolarity

/-- Classical Adjoint Logic (`CAL`) De Morgan polarity involution:
`+ ↔ -` (strict value ↔ virtual demand) and `∧ ↔ ∨` (memoized value DAG sharing ↔ control join sharing). -/
@[expose] def calDual : SysDPolarity → SysDPolarity
  | .pos    => .neg
  | .neg    => .pos
  | .need   => .coneed
  | .coneed => .need

/-- Whether a binder materializes an explicit DAG or trace binding (`pos`, `need`) rather than
inlining demand or control (`neg`, `coneed`). -/
@[expose] def isProducerFocused : SysDPolarity → Bool
  | .pos  => true
  | .need => true
  | .neg  => false
  | .coneed => false

/-- `calDual` is strictly involutive (`(p^⊥)^⊥ = p`). -/
theorem calDual_involutive (p : SysDPolarity) : calDual (calDual p) = p := by
  cases p <;> rfl

/-- `calDual` has no fixed points (`p^⊥ ≠ p`), eliminating Lafont's critical pair on polarized cuts. -/
theorem calDual_no_fixpoint (p : SysDPolarity) : calDual p ≠ p := by
  cases p <;> decide

/-- `calDual` complements producer-focus (`μ`-priority vs `μ̃`-priority). -/
theorem isProducerFocused_calDual (p : SysDPolarity) :
    isProducerFocused (calDual p) = !(isProducerFocused p) := by
  cases p <;> rfl

end SysDPolarity

end Aurora.Core

end

#verify_constructive
  Aurora.Core.FIPGrade.sub_refl
  Aurora.Core.FIPGrade.sub_trans
  Aurora.Core.FIPGrade.sub_antisymm
  Aurora.Core.FIPGrade.skewLe_refl
  Aurora.Core.FIPGrade.skewLe_trans
  Aurora.Core.FIPGrade.skewLe_antisymm
  Aurora.Core.FIPGrade.skewLe_iff_supplies
  Aurora.Core.FIPGrade.uniqueness_linearity_opposite
  Aurora.Core.FIPGrade.linExact_neither_droppable_nor_duplicable
  Aurora.Core.FIPGrade.add_comm
  Aurora.Core.FIPGrade.add_assoc
  Aurora.Core.FIPGrade.add_mono
  Aurora.Core.FIPGrade.closure_lock
  Aurora.Core.FIPGrade.exact_closure_lock
  Aurora.Core.FIPGrade.mul_mono_right
  Aurora.Core.FIPGrade.mul_skew_assoc
  Aurora.Core.FIPGrade.mul_not_assoc
  Aurora.Core.FIPGrade.mul_assoc_of_ne_bot
  Aurora.Core.FIPGrade.right_skew_distrib
  Aurora.Core.FIPGrade.left_skew_distrib
  Aurora.Core.AuroraMode.modeLe_trans
  Aurora.Core.AuroraMode.lkDual_involutive
  Aurora.Core.AuroraMode.ghost_no_downward_flow
  Aurora.Core.AuroraMode.canFlowRuntime_trans
  Aurora.Core.AuroraMode.ghost_isolated_transitively
  Aurora.Core.SysDPolarity.calDual_involutive
  Aurora.Core.SysDPolarity.calDual_no_fixpoint
  Aurora.Core.SysDPolarity.isProducerFocused_calDual
