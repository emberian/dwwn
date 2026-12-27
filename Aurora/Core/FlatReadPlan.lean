module

public import Aurora.Core.BunchedUmem.SupportAndLease

/-!
The source of a read is a function, even for unbounded value types like Nat.
Specialize it to finite sets of answers per key. The sets need only cover
the worlds being queried, not the whole value type. The result contains no
closures. The same code handles every covered world, including new combinations
of the answers. Single-world specialization is total for arbitrary value types.
-/
public section
namespace Aurora.Core.IncrementalReplay
open Umem

namespace FlatReadPlan

inductive Row (K V R : Type) where
  | halt (result : R)
  | read (key : K) (edges : List (V × Nat))

end FlatReadPlan

structure FlatReadPlan (K V R : Type) where
  code : Array (FlatReadPlan.Row K V R)
  root : Nat

namespace FlatReadPlan

variable {K V R : Type}

@[expose] def Covers (choices : K → List V) (ρ : K → V) : Prop :=
  ∀ k, ρ k ∈ choices k

abbrev Code (K V R : Type) := Array (Row K V R)

variable [DecidableEq V]

@[expose] def jump (v : V) : List (V × Nat) → Option Nat
  | [] => none
  | (u, pc) :: rest => if v = u then some pc else jump v rest

/-- Invalid addresses, missing edges and cycles all fail closed. -/
@[expose] def loop (code : Code K V R) (ρ : K → V) :
    Nat → Nat → List K → Option (R × List K)
  | 0, _, _ => none
  | n+1, pc, acc => do
    match ← code[pc]? with
    | .halt r => return (r, acc.reverse)
    | .read k edges => loop code ρ n (← jump (ρ k) edges) (k :: acc)

@[expose] def eval (p : FlatReadPlan K V R) (ρ : K → V) :=
  loop p.code ρ p.code.size p.root []

variable [DecidableEq K]

/-- Equality of the restricted subtrees. A hash hit only selects candidates.
No extensional comparison of arbitrary host continuations is needed. -/
@[expose] def same (choices : K → List V) (eqR : Option (DecidableEq R)) :
    ReadTree K V R → ReadTree K V R → Bool
  | .ret x, .ret y => match eqR with
    | none => false
    | some de => @decide (x = y) (de x y)
  | .read k f, .read j g =>
    decide (k = j) && (choices k).all fun v => same choices eqR (f v) (g v)
  | .ret _, .read .. | .read .., .ret _ => false

omit [DecidableEq V] in
theorem same_sound {choices : K → List V} {eqR : Option (DecidableEq R)}
    {ρ : K → V} (covered : Covers choices ρ) (t u : ReadTree K V R)
    (h : same choices eqR t u = true) : t.evalWithLog ρ = u.evalWithLog ρ := by
  induction t generalizing u with
  | ret r =>
    cases u with
    | ret s =>
      cases eqR with
      | none => cases h
      | some de =>
        letI := de
        simp only [same, decide_eq_true_eq] at h
        rw [h]
    | read => cases h
  | read k f ih =>
    cases u with
    | ret => cases h
    | read j g =>
      simp only [same, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨rfl, hs⟩ := h
      simp only [ReadTree.evalWithLog, ih _ _ (hs _ (covered k))]

omit [DecidableEq V] in
theorem same_refl (choices : K → List V) (de : DecidableEq R) (t : ReadTree K V R) :
    same choices (some de) t t = true := by
  induction t with
  | ret r =>
    letI := de
    simp [same]
  | read k f ih =>
    simp only [same, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true]
    refine ⟨trivial, ?_⟩
    exact fun v _ => ih v

/-- Lean permits the pointer-equality optimization only at concrete types
whose runtime representation retains the compared data. The kernel sees
the exact same structural comparison regardless of specialization. -/
class Shortcut (T : Type) where
  check : (a b : T) → (k : Unit → Bool) → (a = b → k () = true) → Bool
  law : ∀ a b k h, check a b k h = k ()

instance (priority := low) {T : Type} : Shortcut T :=
  ⟨fun _ _ k _ => k (), fun _ _ _ _ => rfl⟩

instance : Shortcut (ReadTree UInt8 Bool Bool) :=
  ⟨fun a b k h => withPtrEq a b k h, fun _ _ _ _ => rfl⟩

instance : Shortcut (ReadTree Nat Bool Bool) :=
  ⟨fun a b k h => withPtrEq a b k h, fun _ _ _ _ => rfl⟩

@[expose] def identical [Shortcut (ReadTree K V R)] (choices : K → List V)
    (eqR : Option (DecidableEq R)) (a b : ReadTree K V R) : Bool :=
  match eqR with
  | none => false
  | some de => Shortcut.check a b (fun _ => same choices (some de) a b)
      (fun eq => by subst b; exact same_refl choices de a)

omit [DecidableEq V] in
theorem identical_sound [Shortcut (ReadTree K V R)] {choices : K → List V}
    {eqR : Option (DecidableEq R)} {ρ : K → V} (covered : Covers choices ρ)
    (a b : ReadTree K V R) (h : identical choices eqR a b = true) :
    a.evalWithLog ρ = b.evalWithLog ρ := by
  cases eqR with
  | none => cases h
  | some de =>
    simp only [identical, Shortcut.law] at h
    exact same_sound covered a b h

/-- Appending to the arena preserves every loaded program. -/
@[expose] def Ext (a b : Code K V R) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → b[i]? = a[i]?

omit [DecidableEq K] [DecidableEq V] in
theorem Ext.refl (a : Code K V R) : Ext a a := ⟨Nat.le_refl _, fun _ _ => rfl⟩

omit [DecidableEq K] [DecidableEq V] in
theorem Ext.trans {a b c : Code K V R} (ab : Ext a b) (bc : Ext b c) : Ext a c :=
  ⟨Nat.le_trans ab.1 bc.1, fun i h =>
    (bc.2 i (Nat.lt_of_lt_of_le h ab.1)).trans (ab.2 i h)⟩

omit [DecidableEq K] [DecidableEq V] in
theorem Ext.push (a : Code K V R) (r : Row K V R) : Ext a (a.push r) :=
  ⟨by rw [Array.size_push]; exact Nat.le_succ _, fun _ h => by rw [Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]⟩

@[expose] def Represents (choices : K → List V) (a : Code K V R)
    (pc : Nat) (t : ReadTree K V R) : Prop :=
  ∀ b, Ext a b → ∀ n, a.size ≤ n → ∀ ρ, Covers choices ρ → ∀ acc,
    loop b ρ n pc acc =
      some ((t.evalWithLog ρ).1, acc.reverse ++ (t.evalWithLog ρ).2)

variable {choices : K → List V} {a b : Code K V R} {pc : Nat} {t : ReadTree K V R}

omit [DecidableEq K] in
theorem Represents.extend (h : Represents choices a pc t) (e : Ext a b) :
    Represents choices b pc t :=
  fun c hc n hn => h c (e.trans hc) n (Nat.le_trans e.1 hn)

abbrev Entry (K V R : Type) := ReadTree K V R × Nat

structure Arena (choices : K → List V) (R : Type) [DecidableEq V] where
  code : Code K V R
  index : Vector (List (Entry K V R)) 64
  valid : ∀ (k : Fin 64) (e : Entry K V R), e ∈ index[k.val]'k.isLt → Represents choices code e.2 e.1

structure Built (s : Arena choices R) (t : ReadTree K V R) where
  arena : Arena choices R
  root : Nat
  grows : Ext s.code arena.code
  correct : Represents choices arena.code root t

-- Give the bounds proof directly. Automatic index arithmetic pulls a
-- general-purpose solver into the executable dependency closure.
private theorem bucket_read {T : Type} {xs : Array T} {size : xs.size = 64}
    {i : Nat} (h : i < 64) :
    (Vector.mk xs size)[i]'h = xs[i]'(size.symm ▸ h) := rfl

variable [Hashable K] [Hashable V]

@[expose] def bucket (choices : K → List V) : ReadTree K V R → UInt64
  | .ret _ => 0
  | .read k _ => (choices k).foldl (fun h v => h * 31 + hash v) (hash k + 1)

@[expose] def save (s : Arena choices R) (t : ReadTree K V R) (row : Row K V R)
    (ok : Represents choices (s.code.push row) s.code.size t) : Built s t :=
  let key : Fin 64 := Fin.ofNat 64 (bucket choices t).toNat
  let entries := (t, s.code.size) :: s.index[key.val]'key.isLt
  let out : Arena choices R := {
    code := s.code.push row
    index := s.index.set key.val entries key.isLt
    valid := by
      intro k e he
      simp only [Vector.set, bucket_read, Array.getElem_set] at he
      split at he
      · rename_i h
        have eq := Fin.ext h
        subst k
        rcases List.mem_cons.mp he with rfl | old
        · exact ok
        · exact (s.valid key _ old).extend (.push _ _)
      · exact (s.valid k _ he).extend (.push _ _) }
  ⟨out, s.code.size, .push _ _, ok⟩

variable [Shortcut (ReadTree K V R)]

@[expose] def reuse (s : Arena choices R) (t : ReadTree K V R)
    (eqR : Option (DecidableEq R)) : Option (Built s t) :=
  let key : Fin 64 := Fin.ofNat 64 (bucket choices t).toNat
  let entries := s.index[key.val]'key.isLt
  match h : entries.find? (fun e => identical choices eqR e.1 t) with
  | none => none
  | some e =>
    some ⟨s, e.2, .refl _, by
      have valid := s.valid key e (List.mem_of_find?_eq_some h)
      have yes := List.find?_some h
      intro b hb n hn ρ cover acc
      rw [valid b hb n hn ρ cover acc,
        identical_sound cover e.1 t yes]⟩

structure Edges (s : Arena choices R) (f : V → ReadTree K V R) (vs : List V) where
  arena : Arena choices R
  edges : List (V × Nat)
  grows : Ext s.code arena.code
  correct : ∀ v ∈ vs, ∃ pc, jump v edges = some pc ∧ Represents choices arena.code pc (f v)

@[expose] def Edges.cons {s : Arena choices R} {f : V → ReadTree K V R}
    {v : V} {vs : List V} (child : Built s (f v)) (tail : Edges child.arena f vs) :
    Edges s f (v :: vs) :=
  ⟨tail.arena, (v, child.root) :: tail.edges, child.grows.trans tail.grows, by
    intro u hu
    rw [jump]
    split
    · next eq =>
      subst u
      exact ⟨_, rfl, child.correct.extend tail.grows⟩
    · next ne => exact tail.correct u ((List.mem_cons.mp hu).resolve_left ne)⟩

@[expose] def emitEdges (f : V → ReadTree K V R)
    (visit : ∀ v (s : Arena choices R), Built s (f v)) :
    ∀ vs (s : Arena choices R), Edges s f vs
  | [], s => ⟨s, [], .refl _, fun _ h => nomatch h⟩
  | v :: vs, s =>
    let child := visit v s
    Edges.cons child (emitEdges f visit vs child.arena)

omit [DecidableEq K] [DecidableEq V] [Hashable K] [Hashable V] [Shortcut (ReadTree K V R)] in
theorem pushed {a b : Code K V R} {row : Row K V R} (h : Ext (a.push row) b) :
    b[a.size]? = some row :=
  (h.2 _ (by rw [Array.size_push]; exact Nat.lt_succ_self _)).trans Array.getElem?_push_size

@[expose] def emit (eqR : Option (DecidableEq R)) :
    ∀ (t : ReadTree K V R) (s : Arena choices R), Built s t
  | .ret r, s =>
    match reuse s (.ret r) eqR with
    | some hit => hit
    | none => save s (.ret r) (.halt r) (by
        intro b hb n hn ρ _ acc
        rw [Array.size_push] at hn
        cases n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
        | succ => simp only [loop, pushed hb, ReadTree.evalWithLog, List.append_nil,
            Bind.bind, Option.bind, Pure.pure])
  | .read k f, s =>
    match reuse s (.read k f) eqR with
    | some hit => hit
    | none =>
      let kids := emitEdges f (fun v => emit eqR (f v)) (choices k) s
      let r := save kids.arena (.read k f) (.read k kids.edges) (by
        intro b hb n hn ρ cover acc
        rw [Array.size_push] at hn
        cases n with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
        | succ n =>
          obtain ⟨i, hi, ok⟩ := kids.correct _ (cover k)
          simp only [loop, pushed hb, hi, Bind.bind, Option.bind, ReadTree.evalWithLog]
          rw [ok b ((Ext.push _ _).trans hb) n (Nat.le_of_succ_le_succ hn) ρ cover]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append])
      ⟨r.arena, r.root, kids.grows.trans r.grows, r.correct⟩

@[expose] def start (choices : K → List V) (R : Type) : Arena choices R :=
  ⟨#[], Vector.replicate 64 [], by
    intro k e h
    simp only [Vector.replicate, bucket_read, Array.getElem_replicate] at h
    exact nomatch h⟩

/-- Opaque results can be compiled for any one world, visiting one path.
Branching batches require decidable equality of results for hash-consing. -/
inductive Domain (K V R : Type) where
  | single (ρ : K → V)
  | batch (answers : K → List V) (eqR : DecidableEq R)

@[expose] def Domain.answers : Domain K V R → K → List V
  | .single ρ => fun k => [ρ k]
  | .batch answers _ => answers

@[expose] def Domain.equality : Domain K V R → Option (DecidableEq R)
  | .single _ => none
  | .batch _ de => some de

@[expose] def compile (t : ReadTree K V R) (d : Domain K V R) : FlatReadPlan K V R :=
  let r := emit d.equality t (start d.answers R)
  ⟨r.arena.code, r.root⟩

theorem compile_correct (t : ReadTree K V R) (d : Domain K V R)
    (ρ : K → V) (cover : Covers d.answers ρ) :
    (compile t d).eval ρ = some (t.evalWithLog ρ) :=
  (emit d.equality t (start d.answers R)).correct _ (.refl _) _ (Nat.le_refl _) ρ cover []

/-- No depth restriction, finite-type assumption or source recheck. -/
theorem compile_total (t : ReadTree K V R) (ρ : K → V) :
    ∃ p, compile t (.single ρ) = p ∧ p.eval ρ = some (t.evalWithLog ρ) :=
  ⟨_, rfl, compile_correct t _ ρ (fun _ => .head _)⟩

/-- Emit a single edge for each possible answer to a read. Several worlds
can supply the same answer, especially after an edit to an unrelated key. -/
@[expose] def batchDomain [DecidableEq R] (worlds : List (K → V)) : Domain K V R :=
  .batch (fun k => (worlds.map (fun ρ => ρ k)).eraseDups) inferInstance

/-- A single program for an arbitrary finite collection of worlds, even
when individual answers are unbounded or some queries are never taken. -/
theorem compile_batch [DecidableEq R] (t : ReadTree K V R) (worlds : List (K → V)) :
    ∃ p, compile t (batchDomain worlds) = p ∧
      ∀ ρ ∈ worlds, p.eval ρ = some (t.evalWithLog ρ) := by
  refine ⟨_, rfl, fun ρ h => compile_correct _ _ _ ?_⟩
  exact fun k => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨ρ, h, rfl⟩)

@[expose] def run (t : ReadTree K V R) (ρ : K → V)
    (d : Domain K V R := .single ρ) (cover : Covers d.answers ρ := by exact fun _ => .head _) :
    R × List K :=
  ((compile t d).eval ρ).get (by rw [compile_correct t d ρ cover]; rfl)

theorem run_correct (t : ReadTree K V R) (ρ : K → V)
    (d : Domain K V R := .single ρ) (cover : Covers d.answers ρ := by exact fun _ => .head _) :
    run t ρ d cover = t.evalWithLog ρ := by
  unfold run
  exact Option.get_of_eq_some _ (compile_correct t d ρ cover)

/-- Two edges target the very same terminal row. -/
@[expose] def sharedRead : ReadTree Nat Bool Bool := .read 3 fun _ => .ret true

@[expose] def both : Domain Nat Bool Bool := .batch (fun _ => [false, true]) inferInstance

theorem covers_witness : Covers both.answers (fun _ => true) :=
  fun _ => .tail _ (.head _)

theorem ext_witness : Ext (#[] : Code Nat Bool Bool) (compile sharedRead both).code :=
  (emit both.equality sharedRead (start both.answers Bool)).grows

theorem represents_witness :
    Represents both.answers (compile sharedRead both).code (compile sharedRead both).root sharedRead :=
  (emit both.equality sharedRead (start both.answers Bool)).correct

theorem shared_read_witness :
    (compile sharedRead both).code.size = 2 ∧
    (compile sharedRead both).eval (fun _ => true) = some (true, [3]) :=
  ⟨rfl, compile_correct _ _ _ covers_witness⟩

end FlatReadPlan
end Aurora.Core.IncrementalReplay
