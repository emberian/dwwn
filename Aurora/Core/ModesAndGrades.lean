module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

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

/-- Closed concrete witness establishing `SkewLe .uniq .omega`. -/
theorem skewLe_uniq_omega_witness : SkewLe .uniq .omega := by
  decide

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

/-- Polarity gate for zero-copy `uniq ⟶ omega` value freezing:
only producer-focused positive/memoized values (`pos`, `need`) may safely freeze from sole-pointer
`uniq` into shared `omega`; negative codata/continuations (`neg`, `coneed`) forbid freezing so
exact-once demand/continuation linearity cannot be violated. -/
@[expose] def isValueFreezeSafe : SysDPolarity → Bool
  | .pos    => true
  | .need   => true
  | .neg    => false
  | .coneed => false

theorem isValueFreezeSafe_forbids_negative :
    isValueFreezeSafe .neg = false ∧ isValueFreezeSafe .coneed = false :=
  ⟨rfl, rfl⟩

theorem isValueFreezeSafe_permits_positive :
    isValueFreezeSafe .pos = true ∧ isValueFreezeSafe .need = true :=
  ⟨rfl, rfl⟩

theorem isValueFreezeSafe_calDual (p : SysDPolarity) :
    isValueFreezeSafe (calDual p) = !(isValueFreezeSafe p) := by
  cases p <;> rfl

end SysDPolarity

/-! ## 3b. Strict Associative Graded Module `UsageGrade ↷ FIPGrade` (`M_use ↷ G_own`) -/

/-- 4-point Usage Semiring (`M_use`) separating usage multiplicity (`zero`, `one`, `omega`, `bot`)
from the 6-point ownership/capability monoid `FIPGrade` (`G_own`), restoring 100% strict
associativity (`0/96`), 100% strict two-sided distributivity (`0/240`), and 100% bimonotonicity. -/
inductive UsageGrade where
  | zero
  | one
  | omega
  | bot
  deriving DecidableEq, Repr, Inhabited

namespace UsageGrade

/-- Additive usage combination (`bot` absorbs; `zero` is identity; `one + one = omega`). -/
@[expose] def add (a b : UsageGrade) : UsageGrade :=
  match a, b with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .zero, y => y
  | x, .zero => x
  | .one, .one => .omega
  | .one, .omega => .omega
  | .omega, .one => .omega
  | .omega, .omega => .omega

/-- Multiplicative usage composition (`zero` absorbs on both sides; `one` is identity). -/
@[expose] def mul (a b : UsageGrade) : UsageGrade :=
  match a, b with
  | .zero, _ => .zero
  | _, .zero => .zero
  | .bot, _ => .bot
  | _, .bot => .bot
  | .one, y => y
  | x, .one => x
  | .omega, .omega => .omega

/-- Scalar module action `u • g` of the 4-point Usage Semiring on the 6-point `FIPGrade` monoid:
- `zero • g = zero`, `one • g = g`;
- `omega` triggers the closure lock (`bot`) on `uniq` and `linExact`, mapping `lin`/`omega` to `omega`;
- `bot • zero = zero`, and `bot • g = bot` for all nonzero grades `g`. -/
@[expose] def act (u : UsageGrade) (g : FIPGrade) : FIPGrade :=
  match u with
  | .zero => .zero
  | .one => g
  | .omega =>
    match g with
    | .zero => .zero
    | .lin | .omega => .omega
    | .uniq | .linExact | .bot => .bot
  | .bot =>
    match g with
    | .zero => .zero
    | .uniq | .lin | .linExact | .omega | .bot => .bot

/-- Decidable diamond demand order on `UsageGrade`: `bot < omega < {one, zero}` (`one ∥ zero`),
characterized exactly by pointwise `SkewLe` of the module action `act`. -/
@[expose] def leB (a b : UsageGrade) : Bool :=
  match a with
  | .bot => true
  | .omega =>
    match b with
    | .bot => false
    | .omega | .one | .zero => true
  | .one =>
    match b with
    | .one => true
    | .zero | .omega | .bot => false
  | .zero =>
    match b with
    | .zero => true
    | .one | .omega | .bot => false

/-- Demand order `UsageLe a b` on the 4-point Usage Semiring. -/
@[expose] def UsageLe (a b : UsageGrade) : Prop :=
  leB a b = true

instance instDecidableUsageLe (a b : UsageGrade) : Decidable (UsageLe a b) :=
  inferInstanceAs (Decidable (leB a b = true))

/-- Closed non-degenerate concrete witness establishing `UsageLe .omega .one`. -/
theorem usageLe_concrete_witness : UsageLe .omega .one := by
  decide

theorem usageLe_refl (u : UsageGrade) : UsageLe u u := by
  cases u <;> decide

theorem usageLe_trans {a b c : UsageGrade} : UsageLe a b → UsageLe b c → UsageLe a c := by
  cases a <;> cases b <;> cases c <;> decide

theorem usageLe_antisymm {a b : UsageGrade} : UsageLe a b → UsageLe b a → a = b := by
  cases a <;> cases b <;> decide

/-- Exact pointwise characterization: `UsageLe u₁ u₂` iff `∀ g, SkewLe (u₁.act g) (u₂.act g)`. -/
theorem usageLe_iff_act_skewLe (u₁ u₂ : UsageGrade) :
    UsageLe u₁ u₂ ↔ ∀ g : FIPGrade, FIPGrade.SkewLe (u₁.act g) (u₂.act g) := by
  constructor
  · intro h g
    revert h
    cases u₁ <;> cases u₂ <;> cases g <;> decide
  · intro h
    have hz := h .zero
    have hu := h .uniq
    have hl := h .lin
    have hle := h .linExact
    have ho := h .omega
    have hb := h .bot
    revert hz hu hl hle ho hb
    cases u₁ <;> cases u₂ <;> decide

theorem add_assoc (a b c : UsageGrade) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem add_comm (a b : UsageGrade) : a.add b = b.add a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : UsageGrade) : (a.mul b).mul c = a.mul (b.mul c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem mul_comm (a b : UsageGrade) : a.mul b = b.mul a := by
  cases a <;> cases b <;> rfl

theorem add_mono {a₁ a₂ b₁ b₂ : UsageGrade} :
    UsageLe a₁ b₁ → UsageLe a₂ b₂ → UsageLe (a₁.add a₂) (b₁.add b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

theorem mul_mono {a₁ a₂ b₁ b₂ : UsageGrade} :
    UsageLe a₁ b₁ → UsageLe a₂ b₂ → UsageLe (a₁.mul a₂) (b₁.mul b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

/-- **100% Strict Associativity (`UsageGrade.act_assoc`, `0/96` exceptions):**
Unlike self-multiplication `FIPGrade.mul`, the module action `UsageGrade ↷ FIPGrade` is strictly
associative across all `4 × 4 × 6 = 96` triples. -/
theorem act_assoc (u₁ u₂ : UsageGrade) (g : FIPGrade) :
    (u₁.mul u₂).act g = u₁.act (u₂.act g) := by
  cases u₁ <;> cases u₂ <;> cases g <;> rfl

/-- **Strict Left Distributivity over `FIPGrade.add` (`0/144` exceptions).** -/
theorem act_distrib_grade_add (u : UsageGrade) (g₁ g₂ : FIPGrade) :
    u.act (g₁.add g₂) = (u.act g₁).add (u.act g₂) := by
  cases u <;> cases g₁ <;> cases g₂ <;> rfl

/-- **Strict Right Distributivity over `UsageGrade.add` (`0/96` exceptions).** -/
theorem act_distrib_usage_add (u₁ u₂ : UsageGrade) (g : FIPGrade) :
    (u₁.add u₂).act g = (u₁.act g).add (u₂.act g) := by
  cases u₁ <;> cases u₂ <;> cases g <;> rfl

/-- **100% Bimonotonicity of `UsageGrade ↷ FIPGrade` across `UsageLe` and `SkewLe`.** -/
theorem act_bimonotone {u₁ u₂ : UsageGrade} {g₁ g₂ : FIPGrade} :
    UsageLe u₁ u₂ → FIPGrade.SkewLe g₁ g₂ → FIPGrade.SkewLe (u₁.act g₁) (u₂.act g₂) := by
  cases u₁ <;> cases u₂ <;> cases g₁ <;> cases g₂ <;> decide

end UsageGrade

/-! ## 4. First-Class Cryptographic Agility (`CryptoAssumptionTag`) -/

/-- Cryptographic assumption classification for proof-system and execution backends.
Blocks rank-1 smooth-conductor Ring-SIS (Kim `2026/3208`) via `isFirstClassValid` requiring
module rank `kappa ≥ 2` on `.moduleSisRankGe2`, while treating hash/ROM/QROM, VOLE correlation,
clear execution, and rank-`κ ≥ 2` Module-SIS (`Akita+Whiteout`, `payPerSupportAjtai`,
`coLatticeThresholdMpc`) as first-class citizens. -/
inductive CryptoAssumptionTag where
  | clearExecution
  | voleCorrelation
  | hashRomQrom
  | moduleSisRankGe2 (kappa : Nat)
  deriving DecidableEq, Repr, Inhabited

namespace CryptoAssumptionTag

/-- First-class validity gate: permits clear execution, VOLE correlation, hash ROM/QROM,
and Module-SIS strictly at rank `kappa ≥ 2` (rejecting rank `0` and rank `1` Ring-SIS). -/
@[expose] def isFirstClassValid : CryptoAssumptionTag → Bool
  | .clearExecution         => true
  | .voleCorrelation        => true
  | .hashRomQrom            => true
  | .moduleSisRankGe2 kappa => decide (2 ≤ kappa)

/-- Blocks rank-0 and rank-1 Ring-SIS (`Kim 2026/3208`). -/
theorem isFirstClassValid_blocks_rank_lt_2 (kappa : Nat) (hLt : kappa < 2) :
    isFirstClassValid (.moduleSisRankGe2 kappa) = false := by
  simp only [isFirstClassValid, decide_eq_false_iff_not]
  omega

/-- Concrete rejection witness for rank-1 Ring-SIS. -/
theorem isFirstClassValid_blocks_rank1 :
    isFirstClassValid (.moduleSisRankGe2 1) = false ∧
    isFirstClassValid (.moduleSisRankGe2 0) = false := by
  decide

/-- Accepts all Module-SIS backends with rank `kappa ≥ 2`. -/
theorem isFirstClassValid_accepts_rank2_plus (kappa : Nat) (hGe : 2 ≤ kappa) :
    isFirstClassValid (.moduleSisRankGe2 kappa) = true := by
  simp only [isFirstClassValid, decide_eq_true_eq]
  exact hGe

/-- All four first-class assumption families pass `isFirstClassValid` at rank `≥ 2`. -/
theorem isFirstClassValid_all_families :
    isFirstClassValid .clearExecution = true ∧
    isFirstClassValid .voleCorrelation = true ∧
    isFirstClassValid .hashRomQrom = true ∧
    isFirstClassValid (.moduleSisRankGe2 2) = true := by
  decide

end CryptoAssumptionTag

/-! ## 5. Lattice / FHE / Blinded-MPC `Coeffect` Algebra & Non-Wraparound Guard -/

/-- Quantitative coeffect resource envelope tracking centered infinity-norm growth (`normInfBound`),
FHE noise budget (`fheNoiseLevel`), blinded interactive sends (`blindSends`), and blinded
multiplicative rounds (`blindProducts`). -/
structure Coeffect where
  normInfBound  : Nat
  fheNoiseLevel : Nat
  blindSends    : Nat
  blindProducts : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Coeffect

/-- Neutral zero coeffect (no norm growth, no noise, zero blinded communication/products). -/
@[expose] def zero : Coeffect := ⟨0, 0, 0, 0⟩

/-- Sequential composition of coeffects (additive across all four coordinates). -/
@[expose] def seq (a b : Coeffect) : Coeffect :=
  { normInfBound  := a.normInfBound + b.normInfBound
    fheNoiseLevel := a.fheNoiseLevel + b.fheNoiseLevel
    blindSends    := a.blindSends + b.blindSends
    blindProducts := a.blindProducts + b.blindProducts }

/-- Parallel composition of coeffects (max on norm & noise depth; sum on blinded communication
and multiplicative volume). -/
@[expose] def par (a b : Coeffect) : Coeffect :=
  { normInfBound  := Nat.max a.normInfBound b.normInfBound
    fheNoiseLevel := Nat.max a.fheNoiseLevel b.fheNoiseLevel
    blindSends    := a.blindSends + b.blindSends
    blindProducts := a.blindProducts + b.blindProducts }

/-- Decidable coordinatewise order `a ≤ b` on `Coeffect`. -/
@[expose] def leB (a b : Coeffect) : Bool :=
  decide (a.normInfBound ≤ b.normInfBound ∧
          a.fheNoiseLevel ≤ b.fheNoiseLevel ∧
          a.blindSends ≤ b.blindSends ∧
          a.blindProducts ≤ b.blindProducts)

/-- Coordinatewise partial order `Coeffect.Le a b`. -/
@[expose] def Le (a b : Coeffect) : Prop :=
  leB a b = true

instance instDecidableLe (a b : Coeffect) : Decidable (Le a b) :=
  inferInstanceAs (Decidable (leB a b = true))

/-- Centered non-wraparound guard modulo `modulus`: `2 * c.normInfBound < modulus`. -/
@[expose] def noWrap (c : Coeffect) (modulus : Nat) : Bool :=
  decide (2 * c.normInfBound < modulus)

/-- Closed non-degenerate witness for `Coeffect.Le`. -/
theorem le_concrete_witness :
    Le ⟨1, 2, 1, 0⟩ ⟨3, 4, 2, 1⟩ := by
  decide

@[simp] theorem seq_zero_left (a : Coeffect) : seq zero a = a := by
  cases a; simp [seq, zero]

@[simp] theorem seq_zero_right (a : Coeffect) : seq a zero = a := by
  cases a; simp [seq, zero]

theorem seq_assoc (a b c : Coeffect) : seq (seq a b) c = seq a (seq b c) := by
  cases a; cases b; cases c; simp [seq, Nat.add_assoc]

theorem seq_comm (a b : Coeffect) : seq a b = seq b a := by
  cases a; cases b; simp [seq, Nat.add_comm]

@[simp] theorem par_zero_left (a : Coeffect) : par zero a = a := by
  cases a; simp [par, zero]

@[simp] theorem par_zero_right (a : Coeffect) : par a zero = a := by
  cases a; simp [par, zero]

theorem par_assoc (a b c : Coeffect) : par (par a b) c = par a (par b c) := by
  cases a; cases b; cases c
  simp only [par, Nat.max_assoc, Nat.add_assoc]

theorem par_comm (a b : Coeffect) : par a b = par b a := by
  cases a; cases b
  simp only [par, Nat.max_comm, Nat.add_comm]

theorem le_refl (a : Coeffect) : Le a a := by
  cases a; simp [Le, leB]

theorem le_trans {a b c : Coeffect} (hab : Le a b) (hbc : Le b c) : Le a c := by
  cases a; cases b; cases c
  simp only [Le, leB, decide_eq_true_eq] at hab hbc ⊢
  omega

theorem le_antisymm {a b : Coeffect} (hab : Le a b) (hba : Le b a) : a = b := by
  cases a; cases b
  simp only [Le, leB, decide_eq_true_eq] at hab hba
  congr 1 <;> omega

theorem seq_mono {a₁ a₂ b₁ b₂ : Coeffect} (ha : Le a₁ b₁) (hb : Le a₂ b₂) :
    Le (seq a₁ a₂) (seq b₁ b₂) := by
  have ha' := of_decide_eq_true ha
  have hb' := of_decide_eq_true hb
  exact decide_eq_true (by dsimp only [seq]; refine ⟨by omega, by omega, by omega, by omega⟩)

theorem par_mono {a₁ a₂ b₁ b₂ : Coeffect} (ha : Le a₁ b₁) (hb : Le a₂ b₂) :
    Le (par a₁ a₂) (par b₁ b₂) := by
  have ha' := of_decide_eq_true ha
  have hb' := of_decide_eq_true hb
  exact decide_eq_true (by
    dsimp only [par]
    refine ⟨?_, ?_, by omega, by omega⟩
    · simp only [Nat.max_def]; split <;> split <;> omega
    · simp only [Nat.max_def]; split <;> split <;> omega)

theorem par_le_seq (a b : Coeffect) : Le (par a b) (seq a b) := by
  exact decide_eq_true (by
    dsimp only [par, seq]
    refine ⟨?_, ?_, by omega, by omega⟩
    · simp only [Nat.max_def]; split <;> omega
    · simp only [Nat.max_def]; split <;> omega)

theorem noWrap_mono {a b : Coeffect} {modulus : Nat} (hle : Le a b)
    (hB : b.noWrap modulus = true) : a.noWrap modulus = true := by
  have hle' := of_decide_eq_true hle
  have hB' := of_decide_eq_true hB
  exact decide_eq_true (by omega)

/-- **Sequential Non-Wraparound Soundness (`noWrap_seq_sound`):**
If `seq a b` satisfies the non-wraparound guard modulo `modulus`, then both `a` and `b`
individually satisfy `noWrap modulus` and their combined centered norm obeys
`2 * (a.normInfBound + b.normInfBound) < modulus`. Conversely, if
`2 * a.normInfBound + 2 * b.normInfBound < modulus`, then `(seq a b).noWrap modulus = true`. -/
theorem noWrap_seq_sound (a b : Coeffect) (modulus : Nat) :
    ((seq a b).noWrap modulus = true →
      a.noWrap modulus = true ∧ b.noWrap modulus = true ∧
      2 * (a.normInfBound + b.normInfBound) < modulus) ∧
    (2 * a.normInfBound + 2 * b.normInfBound < modulus →
      (seq a b).noWrap modulus = true) := by
  constructor
  · intro h
    have h' : 2 * (a.normInfBound + b.normInfBound) < modulus := of_decide_eq_true h
    exact ⟨decide_eq_true (by omega), decide_eq_true (by omega), h'⟩
  · intro h
    exact decide_eq_true (by dsimp only [seq]; omega)

theorem noWrap_par_sound {a b : Coeffect} {modulus : Nat}
    (ha : a.noWrap modulus = true) (hb : b.noWrap modulus = true) :
    (par a b).noWrap modulus = true := by
  have ha' : 2 * a.normInfBound < modulus := of_decide_eq_true ha
  have hb' : 2 * b.normInfBound < modulus := of_decide_eq_true hb
  exact decide_eq_true (by dsimp only [par]; simp only [Nat.max_def]; split <;> omega)

end Coeffect

/-! ## 6. Harper–Sterling / Theocharis–Brady Unified Phase Lattice (`PhaseEnv`, `PhaseProp`) -/

/-- Unified phase environment combining four modal phase dimensions:
- `era`: static/erasure phase (`true` in compile-time/ghost erasure phase, `false` at runtime);
- `unfoldSet`: Controlled-Unfolding symbol set (which sealed definitions are currently transparent);
- `pubView`: public observational projection (`true` restricts view to public outputs);
- `behavOnly`: `calf` behavior-only modality (`true` collapses cost differences to extensional behavior). -/
structure PhaseEnv where
  era       : Bool
  unfoldSet : Nat → Bool
  pubView   : Bool
  behavOnly : Bool

namespace PhaseEnv

/-- Standard runtime cost-sensitive phase (`era = false`, no symbols unfolded, `pubView = true`,
`behavOnly = false`). -/
@[expose] def runtime : PhaseEnv :=
  { era := false, unfoldSet := fun _ => false, pubView := true, behavOnly := false }

/-- `calf` extensional behavior phase (`behavOnly = true`, cost differences identified). -/
@[expose] def behavior : PhaseEnv :=
  { era := false, unfoldSet := fun _ => false, pubView := true, behavOnly := true }

/-- Static/ghost phase with Controlled-Unfolding symbol set `U`. -/
@[expose] def ghost (U : Nat → Bool) : PhaseEnv :=
  { era := true, unfoldSet := U, pubView := false, behavOnly := true }

/-- Phase refinement / entailment order: every positive phase proposition holding in `q` also
holds in `p` (`p` is at least as informative/abstract as `q`). -/
@[expose] def Entails (p q : PhaseEnv) : Prop :=
  (q.era = true → p.era = true) ∧
  (∀ sym : Nat, q.unfoldSet sym = true → p.unfoldSet sym = true) ∧
  (q.pubView = true → p.pubView = true) ∧
  (q.behavOnly = true → p.behavOnly = true)

/-- Closed non-degenerate concrete witness for `PhaseEnv.Entails`. -/
theorem entails_concrete_witness :
    Entails
      { era := true, unfoldSet := fun s => s == 7, pubView := true, behavOnly := true }
      behavior :=
  ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ => rfl), (fun _ => rfl)⟩

theorem entails_refl (p : PhaseEnv) : Entails p p :=
  ⟨fun h => h, fun _ h => h, fun h => h, fun h => h⟩

theorem entails_trans {p q r : PhaseEnv} (hpq : Entails p q) (hqr : Entails q r) :
    Entails p r :=
  ⟨fun h => hpq.1 (hqr.1 h),
   fun s h => hpq.2.1 s (hqr.2.1 s h),
   fun h => hpq.2.2.1 (hqr.2.2.1 h),
   fun h => hpq.2.2.2 (hqr.2.2.2 h)⟩

end PhaseEnv

/-- Syntactic positive propositions in the Harper–Sterling / Theocharis–Brady unified phase lattice. -/
inductive PhaseProp where
  | bot
  | top
  | erased
  | unfolded (sym : Nat)
  | publicOnly
  | behaviorPhase
  | conj (a b : PhaseProp)
  | disj (a b : PhaseProp)
  deriving DecidableEq, Repr, Inhabited

namespace PhaseProp

/-- Evaluate a `PhaseProp` in a concrete `PhaseEnv`. -/
@[expose] def holds (env : PhaseEnv) : PhaseProp → Bool
  | .bot           => false
  | .top           => true
  | .erased        => env.era
  | .unfolded sym  => env.unfoldSet sym
  | .publicOnly    => env.pubView
  | .behaviorPhase => env.behavOnly
  | .conj a b      => holds env a && holds env b
  | .disj a b      => holds env a || holds env b

/-- Positive phase propositions are monotone along `PhaseEnv.Entails`. -/
theorem holds_mono {p q : PhaseEnv} (hEnt : PhaseEnv.Entails p q) :
    (φ : PhaseProp) → φ.holds q = true → φ.holds p = true
  | .bot, h => by cases h
  | .top, _ => rfl
  | .erased, h => hEnt.1 h
  | .unfolded sym, h => hEnt.2.1 sym h
  | .publicOnly, h => hEnt.2.2.1 h
  | .behaviorPhase, h => hEnt.2.2.2 h
  | .conj a b, h => by
    simp only [holds, Bool.and_eq_true] at h ⊢
    exact ⟨holds_mono hEnt a h.1, holds_mono hEnt b h.2⟩
  | .disj a b, h => by
    simp only [holds, Bool.or_eq_true] at h ⊢
    cases h with
    | inl ha => exact Or.inl (holds_mono hEnt a ha)
    | inr hb => exact Or.inr (holds_mono hEnt b hb)

end PhaseProp

/-- Cost-annotated computation result for the `calf` cost-vs-behavior modality. -/
structure CostedVal (α : Type) where
  val  : α
  cost : Nat
  deriving DecidableEq, Repr

/-- Project a `CostedVal α` through a `PhaseEnv`: under `behaviorPhase` (`env.behavOnly = true`),
cost annotations collapse to `0`, leaving pure extensional behavior. -/
@[expose] def projectCosted {α : Type} (env : PhaseEnv) (cv : CostedVal α) : CostedVal α :=
  if PhaseProp.behaviorPhase.holds env then { cv with cost := 0 } else cv

/-- Project an erased static/ghost value through a `PhaseEnv`: at runtime (`env.era = false`),
erased values collapse uniformly to `none`. -/
@[expose] def projectErased {α : Type} (env : PhaseEnv) (v : α) : Option α :=
  if PhaseProp.erased.holds env then some v else none

/-- **`calf` Behavior Modality (`phase_behavior_identifies_cost_differences`):**
Under any `PhaseEnv` where `PhaseProp.behaviorPhase` holds (`env.behavOnly = true`), two computations
producing the same value `x` at arbitrary distinct costs `c₁, c₂` project to identical observations.
Conversely, in `PhaseEnv.runtime` (`behavOnly = false`), distinct costs remain distinguishable. -/
theorem phase_behavior_identifies_cost_differences {α : Type}
    (env : PhaseEnv) (hBehav : PhaseProp.behaviorPhase.holds env = true)
    (x : α) (c₁ c₂ : Nat) :
    projectCosted env ⟨x, c₁⟩ = projectCosted env ⟨x, c₂⟩ := by
  simp only [projectCosted, hBehav, ↓reduceIte]

/-- Sharpness witness: in `PhaseEnv.runtime`, distinct costs `1 ≠ 7` are NOT collapsed. -/
theorem phase_runtime_distinguishes_costs :
    projectCosted PhaseEnv.runtime (⟨42, 1⟩ : CostedVal Nat) ≠
    projectCosted PhaseEnv.runtime (⟨42, 7⟩ : CostedVal Nat) := by
  decide

/-- **Runtime Erasure Collapse (`phase_erased_collapses_at_runtime`):**
Under any `PhaseEnv` where `PhaseProp.erased` does not hold (`env.era = false`), any two static/ghost
values `v₁, v₂` collapse identically to `none` at runtime. -/
theorem phase_erased_collapses_at_runtime {α : Type}
    (env : PhaseEnv) (hRuntime : PhaseProp.erased.holds env = false)
    (v₁ v₂ : α) :
    projectErased env v₁ = projectErased env v₂ ∧
    projectErased env v₁ = none := by
  simp only [projectErased, hRuntime, Bool.false_eq_true, ↓reduceIte, and_self]

/-- Controlled-Unfolding soundness witness: sealing symbol `s` hides it outside `unfoldSet`,
while adding `s` to `unfoldSet` opens `PhaseProp.unfolded s`. -/
theorem phase_controlled_unfolding_witness :
    PhaseProp.holds PhaseEnv.runtime (.unfolded 42) = false ∧
    PhaseProp.holds (PhaseEnv.ghost (fun s => s == 42)) (.unfolded 42) = true := by
  decide

end Aurora.Core

end
