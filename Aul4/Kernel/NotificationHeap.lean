module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Lithium.Verify
public import Aul4.Kernel.Notification

/-!
# Signal and wait on a notification in memory

A notification is seven words: state tag, badge, head and tail of the wait
queue, bound thread, whether the bound thread is blocked, identifier. The wait
queue is linked through one word per thread, in a table indexed by thread. A
thread is stored as its number plus one, so zero is the null pointer, and a
thread in no queue has a null link.

`Represents` says what memory holds for a `NotificationObj`. It reads the
object through its own accessors and determines it (`represents_injective`).
`signalProg` and `waitProg` are surface programs with loads, stores and
branches. They are checked by `lithiumCheck`, one symbolic run per shape of
the object, and `notifySignal_heap` and `notifyWait_heap` then state that
running them computes `notifySignal` and `notifyWait`. A step touches at most
the object and one link word, so the length of the queue is not bounded. What
is bounded is the numbering: identifiers below `2 ^ 64`, threads below
`2 ^ 64 - 1`.
-/
@[expose] public section
namespace Aul4.NotificationHeap
open Aurora.Core Aurora.Core.Syntax Aurora.Core.Spatial Aurora.Core.Umem
open Aurora.Lithium.Sym Aurora.Surface.Core

/-! ## Layout -/

/-- Null is zero. -/
def threadWord (t : ThreadId) : BitVec 64 := BitVec.ofNat 64 (t + 1)

def threadWord? : Option ThreadId → BitVec 64
  | none => 0
  | some t => threadWord t

/-- Where the object starts, and where the table of links starts. -/
structure Layout where
  obj : BitVec 64
  links : BitVec 64

def Layout.link (lay : Layout) (t : ThreadId) : BitVec 64 := lay.links + threadWord t * 8

def tagWord : NotificationState → BitVec 64
  | .idle => 0
  | .waiting .. => 1
  | .active .. => 2

def objCells (lay : Layout) (o : NotificationObj) : List Cell :=
  [⟨7, lay.obj, tagWord o.state⟩,
    ⟨7, lay.obj + 8, o.badge⟩,
    ⟨7, lay.obj + 16, threadWord? o.waitQueue.head?⟩,
    ⟨7, lay.obj + 24, threadWord? o.waitQueue.getLast?⟩,
    ⟨7, lay.obj + 32, threadWord? o.boundTcb⟩,
    ⟨7, lay.obj + 40, if o.boundBlocked then 1 else 0⟩,
    ⟨7, lay.obj + 48, BitVec.ofNat 64 o.ntfnId⟩]

/-- The links of a queue in order, the last one holding `stop`. -/
def chain (lay : Layout) : List ThreadId → BitVec 64 → List Cell
  | [], _ => []
  | t :: ts, stop =>
    ⟨7, lay.link t, match ts with | [] => stop | u :: _ => threadWord u⟩ :: chain lay ts stop

def unqueued (lay : Layout) (ts : List ThreadId) : List Cell := ts.map fun t => ⟨7, lay.link t, 0⟩

/-- Numbers that a word can hold. -/
structure Fits (threads : List ThreadId) (o : NotificationObj) : Prop where
  id : o.ntfnId < 2 ^ 64
  threads : ∀ t ∈ threads, t + 1 < 2 ^ 64
  bound : ∀ t, o.boundTcb = some t → t + 1 < 2 ^ 64

/-- The heap `w` holds the object `o` and the link word of every thread in
`threads`, and nothing else. The queued threads are linked in queue order. -/
def Represents (lay : Layout) (threads : List ThreadId) (o : NotificationObj)
    (w : UmemView) : Prop :=
  Fits threads o ∧ ∃ others, (o.waitQueue ++ others).Perm threads ∧
    CellsSat (objCells lay o ++ (chain lay o.waitQueue 0 ++ unqueued lay others)) w

/-! ## Programs -/

def scope (arg : String) : PhiScope := [("ntfn", .addr, .pub), ("links", .word64, .pub), (arg, .word64, .pub)]

def args (lay : Layout) (arg : BitVec 64) (name : String) : PhiEnv (phiCtxOf (scope name)) :=
  .cons (ty := .addr) (sec := .pub) lay.obj
    (.cons (ty := .word 64) (sec := .pub) lay.links
      (.cons (ty := .word 64) (sec := .pub) arg .nil))

def field (off : UInt64) : SurfExpr := .addrOffset (.var "ntfn") off

def linkOf (thread : String) : SurfExpr :=
  .wordToAddr (.bvBin .add (.var "links") (.bvBin .mul (.var thread) (.litWord64 8)))

def load (at_ : SurfExpr) (x : String) (k : SurfTerm) : SurfTerm :=
  .capLoad 7 7 (.litCap 1 7 3) at_ 8 x .omega k

def store (at_ v : SurfExpr) (k : SurfTerm) : SurfTerm :=
  .capStore 7 7 (.litCap 1 7 3) at_ v 8 k

def isZero (e : SurfExpr) : SurfExpr := .ult64 e (.litWord64 1)

def same (a b : SurfExpr) : SurfExpr := isZero (.bvBin .bitXor a b)

/-- The core has no `or`. -/
def orWord (a b : SurfExpr) : SurfExpr := .bvBin .bitXor (.bvBin .bitXor a b) (.bvBin .bitAnd a b)

def noWake : SurfTerm := .ret (.inl .litUnit (.prod .word64 .word64))

def wake (thread badge : SurfExpr) : SurfTerm := .ret (.inr .unit (.pair thread badge))

/-- `merge` is how a second signal combines with the pending badge. -/
def signalWith (merge : SurfExpr → SurfExpr → SurfExpr) : SurfTerm :=
  load (field 0) "tag" <|
  .ifMux (isZero (.var "tag"))
    (load (field 40) "blocked" <| load (field 32) "bound" <|
      .ifMux (isZero (.var "blocked")) latch <|
      .ifMux (isZero (.var "bound")) latch <|
      store (field 40) (.litWord64 0) <| wake (.var "bound") (.var "badge")) <|
  .ifMux (.ult64 (.var "tag") (.litWord64 2))
    (load (field 16) "head" <| load (linkOf "head") "next" <|
      store (linkOf "head") (.litWord64 0) <| store (field 16) (.var "next") <|
      load (field 32) "bound" <|
      .ifMux (isZero (.var "next"))
        (store (field 24) (.litWord64 0) <| store (field 0) (.litWord64 0) unblock)
        unblock)
    (load (field 8) "old" <| store (field 8) (merge (.var "old") (.var "badge")) noWake)
where
  latch := .ifMux (isZero (.var "badge")) noWake <|
    store (field 8) (.var "badge") <| store (field 0) (.litWord64 2) noWake
  unblock := .ifMux (same (.var "bound") (.var "head"))
    (store (field 40) (.litWord64 0) <| wake (.var "head") (.var "badge"))
    (wake (.var "head") (.var "badge"))

def signalProg : SurfTerm := signalWith orWord

/-- `reset` is what remains in the badge once it has been delivered. -/
def waitWith (reset : SurfExpr) : SurfTerm :=
  load (field 0) "tag" <|
  .ifMux (isZero (.var "tag"))
    (store (field 16) (.var "caller") <| store (field 24) (.var "caller") <|
      store (field 0) (.litWord64 1) noWake) <|
  .ifMux (.ult64 (.var "tag") (.litWord64 2))
    (load (field 24) "tail" <| store (linkOf "tail") (.var "caller") <|
      store (field 24) (.var "caller") noWake)
    (load (field 8) "old" <| store (field 8) reset <| store (field 0) (.litWord64 0) <|
      wake (.var "caller") (.var "old"))

def waitProg : SurfTerm := waitWith (.litWord64 0)

/-! ## Symbolic specifications

Variables: 0 object, 1 links, 2 the argument, 3 bound thread, 4 blocked flag,
5 identifier, 6 to 8 whatever the case names. -/

abbrev resTy : Ty stdAlgSig := .sum .unit (.prod (.word 64) (.word 64))

def symObj (tag badge head tail blocked : SWord) : List SCell :=
  [⟨7, .var 0, tag⟩, ⟨7, .bin .add (.var 0) (.lit 8), badge⟩,
    ⟨7, .bin .add (.var 0) (.lit 16), head⟩, ⟨7, .bin .add (.var 0) (.lit 24), tail⟩,
    ⟨7, .bin .add (.var 0) (.lit 32), .var 3⟩, ⟨7, .bin .add (.var 0) (.lit 40), blocked⟩,
    ⟨7, .bin .add (.var 0) (.lit 48), .var 5⟩]

def symLink (thread value : SWord) : SCell :=
  ⟨7, .bin .add (.var 1) (.bin .mul thread (.lit 8)), value⟩

def symWake (thread badge : SWord) : SVal resTy := .inr (.pair (.word thread) (.word badge))

def zero (e : SWord) : SProp := .ult e (.lit 1)

def symOr (a b : SWord) : SWord := .bin .bitXor (.bin .bitXor a b) (.bin .bitAnd a b)

def spec (name : String) (pure : List SProp) (pre post : List SCell) (ret : SVal resTy) :
    Spec (phiCtxOf (scope name)) where
  nvars := 9
  params := .cons (.addr (.var 0)) (.cons (.word (.var 1)) (.cons (.word (.var 2)) .nil))
  pre := pre
  prePure := pure
  post := post
  ret := ⟨resTy, ret⟩
  meter := 12

/-- Idle with the bound thread blocked: it is woken and nothing is latched. -/
def signalBound : Spec (phiCtxOf (scope "badge")) :=
  spec "badge" [.not (zero (.var 4)), .not (zero (.var 3))]
    (symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.var 4))
    (symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0)) (symWake (.var 3) (.var 2))

/-- Idle with nobody to wake, either because the flag is clear or because no
thread is bound. A zero badge changes nothing. -/
def signalIdle (clear empty : Bool) : Spec (phiCtxOf (scope "badge")) :=
  spec "badge"
    ((if empty then zero (.var 2) else .not (zero (.var 2))) ::
      if clear then [zero (.var 4)] else [.not (zero (.var 4)), zero (.var 3)])
    (symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.var 4))
    (if empty then symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.var 4)
      else symObj (.lit 2) (.var 2) (.lit 0) (.lit 0) (.var 4)) (.inl .unit)

/-- A queue whose first thread is variable 6. `last`: it is alone. `isBound`:
it is also the bound thread, whose blocked flag is then cleared. -/
def signalQueue (last isBound : Bool) : Spec (phiCtxOf (scope "badge")) :=
  let next : SWord := if last then .lit 0 else .var 7
  let flag : SWord := if isBound then .lit 0 else .var 4
  let eq := zero (.bin .bitXor (.var 3) (.var 6))
  spec "badge" ((if isBound then eq else .not eq) :: if last then [] else [.not (zero (.var 7))])
    (symObj (.lit 1) (.lit 0) (.var 6) (if last then .var 6 else .var 8) (.var 4) ++
      [symLink (.var 6) next])
    ((if last then symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) flag
      else symObj (.lit 1) (.lit 0) (.var 7) (.var 8) flag) ++ [symLink (.var 6) (.lit 0)])
    (symWake (.var 6) (.var 2))

def signalActive : Spec (phiCtxOf (scope "badge")) :=
  spec "badge" [] (symObj (.lit 2) (.var 6) (.lit 0) (.lit 0) (.var 4))
    (symObj (.lit 2) (symOr (.var 6) (.var 2)) (.lit 0) (.lit 0) (.var 4)) (.inl .unit)

def waitIdle : Spec (phiCtxOf (scope "caller")) :=
  spec "caller" [] (symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.var 4))
    (symObj (.lit 1) (.lit 0) (.var 2) (.var 2) (.var 4)) (.inl .unit)

/-- Variable 6 is the first thread of the queue and 8 the last. -/
def waitQueued : Spec (phiCtxOf (scope "caller")) :=
  spec "caller" []
    (symObj (.lit 1) (.lit 0) (.var 6) (.var 8) (.var 4) ++ [symLink (.var 8) (.lit 0)])
    (symObj (.lit 1) (.lit 0) (.var 6) (.var 2) (.var 4) ++ [symLink (.var 8) (.var 2)])
    (.inl .unit)

def waitActive : Spec (phiCtxOf (scope "caller")) :=
  spec "caller" [] (symObj (.lit 2) (.var 6) (.lit 0) (.lit 0) (.var 4))
    (symObj (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.var 4)) (symWake (.var 2) (.var 6))

set_option maxRecDepth 16384 in
theorem signal_checked :
    lithiumCheck (scope "badge") signalBound signalProg = some [] ∧
    (∀ clear empty, lithiumCheck (scope "badge") (signalIdle clear empty) signalProg = some []) ∧
    (∀ last isBound,
      lithiumCheck (scope "badge") (signalQueue last isBound) signalProg = some []) ∧
    lithiumCheck (scope "badge") signalActive signalProg = some [] := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem wait_checked :
    lithiumCheck (scope "caller") waitIdle waitProg = some [] ∧
    lithiumCheck (scope "caller") waitQueued waitProg = some [] ∧
    lithiumCheck (scope "caller") waitActive waitProg = some [] := by
  decide +kernel

set_option maxRecDepth 16384 in
/-- A second signal that overwrites the pending badge instead of adding to it
is refused, and so is a wait that leaves the delivered badge behind. -/
theorem lost_signal_and_stale_badge_rejected :
    lithiumCheck (scope "badge") signalActive (signalWith fun _ new => new) = none ∧
    lithiumCheck (scope "caller") waitActive (waitWith (.var "old")) = none := by
  decide +kernel

/-! ## Words -/

private theorem zero_iff (x : BitVec 64) : BitVec.ult x 1 = true ↔ x = 0 := by
  simp only [BitVec.ult, decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have one : (1 : BitVec 64).toNat = 1 := rfl
    have none : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · rintro rfl
    decide

private theorem zero_is_zero : BitVec.ult (0 : BitVec 64) 1 = true := by decide

private theorem one_not_zero : ¬BitVec.ult (1 : BitVec 64) 1 = true := by decide

private theorem tags_distinct : (0 : BitVec 64) ≠ 1 ∧ (0 : BitVec 64) ≠ 2 ∧ (1 : BitVec 64) ≠ 2 := by
  decide

theorem xor_zero_iff (a b : BitVec 64) :
    BitVec.ult (evalBvBin .bitXor a b) 1 = true ↔ a = b := by
  rw [zero_iff, evalBvBin_bitXor]
  exact BitVec.xor_eq_zero_iff

theorem or_word (a b : BitVec 64) :
    evalBvBin .bitXor (evalBvBin .bitXor a b) (evalBvBin .bitAnd a b) = a ||| b := by
  rw [evalBvBin_bitXor, evalBvBin_bitXor, evalBvBin_bitAnd]
  show (a ^^^ b) ^^^ (a &&& b) = a ||| b
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

theorem threadWord_ne_zero {t : ThreadId} (h : t + 1 < 2 ^ 64) : threadWord t ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [threadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact absurd this (Nat.succ_ne_zero t)

theorem threadWord_injective {t u : ThreadId} (ht : t + 1 < 2 ^ 64) (hu : u + 1 < 2 ^ 64)
    (e : threadWord t = threadWord u) : t = u := by
  have := congrArg BitVec.toNat e
  simp only [threadWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu] at this
  exact Nat.succ.inj this

theorem threadWord?_injective {a b : Option ThreadId} (ha : ∀ t, a = some t → t + 1 < 2 ^ 64)
    (hb : ∀ t, b = some t → t + 1 < 2 ^ 64) (e : threadWord? a = threadWord? b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some u => exact absurd e.symm (threadWord_ne_zero (hb u rfl))
  | some t =>
    cases b with
    | none => exact absurd e (threadWord_ne_zero (ha t rfl))
    | some u => exact congrArg some (threadWord_injective (ha t rfl) (hb u rfl) e)

/-! ## Queues -/

theorem chain_append (lay : Layout) (l : ThreadId) (stop : BitVec 64) : (ts : List ThreadId) →
    chain lay (ts ++ [l]) stop = chain lay ts (threadWord l) ++ [⟨7, lay.link l, stop⟩]
  | [] => rfl
  | [_] => rfl
  | t :: u :: us => congrArg (List.cons _) (chain_append lay l stop (u :: us))

private theorem chain_injective {lay : Layout} {w : UmemView} {cs ds : List Cell}
    (hc : CellsSat cs w) (hd : CellsSat ds w) {bound : List ThreadId → Prop}
    (small : ∀ {t ts}, bound (t :: ts) → t + 1 < 2 ^ 64 ∧ bound ts) :
    (t : ThreadId) → (ts us : List ThreadId) → bound (t :: ts) → bound (t :: us) →
    (∀ c ∈ chain lay (t :: ts) 0, c ∈ cs) → (∀ c ∈ chain lay (t :: us) 0, c ∈ ds) → ts = us
  | _, ts, us, bt, bu, inC, inD => by
    have next := hc.value_unique hd (inC _ (List.mem_cons_self ..)) (inD _ (List.mem_cons_self ..))
    cases ts with
    | nil =>
      cases us with
      | nil => rfl
      | cons u us => exact absurd next.symm (threadWord_ne_zero (small (small bu).2).1)
    | cons v vs =>
      cases us with
      | nil => exact absurd next (threadWord_ne_zero (small (small bt).2).1)
      | cons u us =>
        have e : v = u := threadWord_injective (small (small bt).2).1 (small (small bu).2).1 next
        subst e
        exact congrArg _ (chain_injective hc hd small v vs us (small bt).2 (small bu).2
          (fun c h => inC c (List.mem_cons_of_mem _ h)) (fun c h => inD c (List.mem_cons_of_mem _ h)))

/-- One heap represents one object. -/
theorem represents_injective {lay : Layout} {threads others : List ThreadId}
    {o p : NotificationObj} {w : UmemView} (ho : Represents lay threads o w)
    (hp : Represents lay others p w) : o = p := by
  obtain ⟨fo, ro, permO, co⟩ := ho
  obtain ⟨fp, rp, permP, cp⟩ := hp
  have word (off : BitVec 64) (x y : BitVec 64)
      (hx : (⟨7, lay.obj + off, x⟩ : Cell) ∈ objCells lay o)
      (hy : (⟨7, lay.obj + off, y⟩ : Cell) ∈ objCells lay p) : x = y :=
    co.value_unique cp (List.mem_append_left _ hx) (List.mem_append_left _ hy)
  have tag := co.value_unique cp (sp := 7) (a := lay.obj)
    (List.mem_append_left _ (List.mem_cons_self ..)) (List.mem_append_left _ (List.mem_cons_self ..))
  have badge := word 8 _ _ (.tail _ (.head _)) (.tail _ (.head _))
  have head := word 16 _ _ (.tail _ (.tail _ (.head _))) (.tail _ (.tail _ (.head _)))
  have bnd := word 32 _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have flag := word 40 _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have ident := word 48 _ _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have linksO : ∀ c ∈ chain lay o.waitQueue 0,
      c ∈ objCells lay o ++ (chain lay o.waitQueue 0 ++ unqueued lay ro) :=
    fun c h => List.mem_append_right _ (List.mem_append_left _ h)
  have linksP : ∀ c ∈ chain lay p.waitQueue 0,
      c ∈ objCells lay p ++ (chain lay p.waitQueue 0 ++ unqueued lay rp) :=
    fun c h => List.mem_append_right _ (List.mem_append_left _ h)
  have smallO : ∀ t ∈ o.waitQueue, t + 1 < 2 ^ 64 :=
    fun t h => fo.threads t (permO.mem_iff.mp (List.mem_append_left _ h))
  have smallP : ∀ t ∈ p.waitQueue, t + 1 < 2 ^ 64 :=
    fun t h => fp.threads t (permP.mem_iff.mp (List.mem_append_left _ h))
  obtain ⟨i, s, b, k⟩ := o
  obtain ⟨j, u, c, l⟩ := p
  have eBound : b = c := threadWord?_injective fo.bound fp.bound bnd
  have eFlag : k = l := by cases k <;> cases l <;> first
    | rfl
    | exact absurd flag tags_distinct.1
    | exact absurd flag tags_distinct.1.symm
  have eId : i = j := by
    have := congrArg BitVec.toNat ident
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fo.id, Nat.mod_eq_of_lt fp.id] using this
  subst eBound eFlag eId
  have eState : s = u := by
    cases s with
    | idle =>
      cases u with
      | idle => rfl
      | waiting => exact absurd tag tags_distinct.1
      | active => exact absurd tag tags_distinct.2.1
    | active x nx =>
      cases u with
      | active y ny =>
        have e : x = y := badge
        subst e
        rfl
      | idle => exact absurd tag tags_distinct.2.1.symm
      | waiting => exact absurd tag tags_distinct.2.2.symm
    | waiting t ts =>
      cases u with
      | waiting v vs =>
        have e : t = v := threadWord_injective (smallO t (List.mem_cons_self ..))
          (smallP v (List.mem_cons_self ..)) head
        subst e
        have rest := chain_injective co cp (bound := fun q => ∀ t ∈ q, t + 1 < 2 ^ 64)
          (fun h => ⟨h _ (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem _ hx)⟩)
          t ts vs smallO smallP linksO linksP
        rw [rest]
      | idle => exact absurd tag tags_distinct.1.symm
      | active => exact absurd tag tags_distinct.2.2
  rw [eState]

/-! ## The programs compute the kernel's functions -/

def wakeVal : Option (ThreadId × BitVec 64) → resTy.denote
  | none => .inl ()
  | some (t, badge) => .inr (threadWord t, badge)

/-- On every machine whose owned heap represents `o`, whatever the frame, the
program returns the encoded wake-up of `r` and leaves the owned heap
representing `r.next`, with the frame intact. At most 12 units of meter are
spent. -/
def Computes (name : String) (prog : SurfTerm) (lay : Layout) (threads : List ThreadId)
    (arg : BitVec 64) (o : NotificationObj) (r : NotificationResult) : Prop :=
  ∀ (s : MachineState) (own frame total : UmemView),
    Represents lay threads o own → 12 ≤ s.meter →
    viewOp own frame = some total → concreteUmemHeapModel.realizes s total →
    ∃ (s' : MachineState) (own' total' : UmemView),
      runProg (scope name) prog resTy (args lay arg name) s = some (.ok (wakeVal r.awakened) s') ∧
      viewOp own' frame = some total' ∧ concreteUmemHeapModel.realizes s' total' ∧
      concreteUmemHeapModel.intact frame s s' ∧ s.meter ≤ s'.meter + 12 ∧
      Represents lay threads r.next own'

/-- The values of the specification variables. -/
def vars (lay : Layout) (arg : BitVec 64) (o : NotificationObj) (x y z : BitVec 64) : Val
  | 0 => lay.obj
  | 1 => lay.links
  | 2 => arg
  | 3 => threadWord? o.boundTcb
  | 4 => if o.boundBlocked then 1 else 0
  | 5 => BitVec.ofNat 64 o.ntfnId
  | 6 => x
  | 7 => y
  | _ => z

/-- One symbolic case, transported to the represented object. -/
private theorem one_shape {name : String} {prog : SurfTerm} {pure : List SProp} {pre post : List SCell}
    {ret : SVal resTy} (check : lithiumCheck (scope name) (spec name pure pre post ret) prog = some [])
    (closed : post.all (fun c => c.bounded 9) = true ∧ ret.bounded 9 = true)
    {lay : Layout} {threads : List ThreadId} {arg : BitVec 64} {o : NotificationObj}
    {r : NotificationResult} (x y z : BitVec 64)
    (facts : Fits threads o → PathHolds (vars lay arg o x y z) pure)
    (heap : ∀ w, Represents lay threads o w → ∃ rest,
      CellsSat (heapDen (vars lay arg o x y z) pre ++ rest) w ∧
      ∀ w', CellsSat (heapDen (vars lay arg o x y z) post ++ rest) w' → Represents lay threads r.next w')
    (result : ret.den (vars lay arg o x y z) = wakeVal r.awakened) :
    Computes name prog lay threads arg o r := by
  intro s own frame total rep meter split real
  obtain ⟨rest, before, after⟩ := heap own rep
  obtain ⟨s', own', total', run, split', real', intact, spent, cells⟩ :=
    lithium_run (scope name) (spec name pure pre post ret) prog resTy ret [] check allHold_nil rfl
      closed (vars lay arg o x y z) (rest.map .word) s own frame total
      (by simpa [CellsSat, ownDen, spec] using before) (facts rep.1) meter split real
  rw [result] at run
  exact ⟨s', own', total', run, split', real', intact, spent, after own' (by simpa [CellsSat, ownDen, spec] using cells)⟩

private theorem one_fact {ρ : Val} {p : SProp} (h : p.den ρ) : PathHolds ρ [p] := by
  intro q hq
  rw [List.mem_singleton.mp hq]
  exact h

private theorem cons_fact {ρ : Val} {p : SProp} {ps : List SProp} (h : p.den ρ)
    (hs : PathHolds ρ ps) : PathHolds ρ (p :: ps) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | tl
  · exact h
  · exact hs q tl

private theorem no_facts {ρ : Val} : PathHolds ρ [] := fun _ h => nomatch h

/-- A cell beside the object goes into the middle of the links. -/
private theorem insert_link (O F U : List Cell) (c : Cell) :
    ((O ++ [c]) ++ (F ++ U)).Perm (O ++ (F ++ c :: U)) := by
  rw [List.append_assoc]
  exact List.Perm.append_left O (List.perm_middle (a := c) (l₁ := F) (l₂ := U)).symm

theorem notifySignal_heap (lay : Layout) (threads : List ThreadId) (o : NotificationObj)
    (badge : BitVec 64) :
    Computes "badge" signalProg lay threads badge o (notifySignal o badge) := by
  obtain ⟨bound?, idle?, queue?, active?⟩ := signal_checked
  obtain ⟨i, state, bound, blocked⟩ := o
  cases state with
  | idle =>
    by_cases wakes : blocked = true ∧ bound ≠ none
    · obtain ⟨rfl, some?⟩ := wakes
      obtain ⟨t, rfl⟩ := Option.ne_none_iff_exists'.mp some?
      refine one_shape bound? (by decide) 0 0 0 (fun fits => ?_) (fun w rep => ?_) rfl
      · exact cons_fact one_not_zero
          (one_fact fun h => threadWord_ne_zero (fits.bound t rfl) ((zero_iff _).mp h))
      · obtain ⟨fits, others, perm, cells⟩ := rep
        exact ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others, perm, h⟩⟩
    · have asleep : NotificationObj.blockedReceiver ⟨i, .idle, bound, blocked⟩ = none := by
        cases blocked with
        | false => rfl
        | true =>
          cases bound with
          | none => rfl
          | some t => exact absurd ⟨rfl, Option.some_ne_none t⟩ wakes
      have step : notifySignal ⟨i, .idle, bound, blocked⟩ badge =
          ⟨⟨i, .ofWord badge, bound, blocked⟩, none⟩ := by
        simp only [notifySignal, asleep]
      rw [step]
      have why (x y z : BitVec 64) : ∃ clear : Bool,
          PathHolds (vars lay badge ⟨i, .idle, bound, blocked⟩ x y z)
            (if clear then [zero (.var 4)] else [.not (zero (.var 4)), zero (.var 3)]) := by
        cases blocked with
        | false => exact ⟨true, one_fact zero_is_zero⟩
        | true =>
          cases bound with
          | none => exact ⟨false, cons_fact one_not_zero (one_fact zero_is_zero)⟩
          | some t => exact absurd ⟨rfl, Option.some_ne_none t⟩ wakes
      obtain ⟨clear, reason⟩ := why 0 0 0
      by_cases none? : badge = 0
      · subst none?
        refine one_shape (idle? clear true) (by cases clear <;> decide) 0 0 0 (fun _ => ?_)
          (fun w rep => ?_) rfl
        · exact cons_fact zero_is_zero reason
        · obtain ⟨fits, others, perm, cells⟩ := rep
          exact ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others, perm, h⟩⟩
      · have latched : NotificationState.ofWord badge = .active badge none? := by
          simp only [NotificationState.ofWord, none?, ↓reduceDIte]
        rw [latched]
        refine one_shape (idle? clear false) (by cases clear <;> decide) 0 0 0 (fun _ => ?_)
          (fun w rep => ?_) rfl
        · exact cons_fact (fun h => none? ((zero_iff _).mp h)) reason
        · obtain ⟨fits, others, perm, cells⟩ := rep
          exact ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others, perm, h⟩⟩
  | active old nz =>
    have both : old ||| badge ≠ 0 := fun e => nz (BitVec.or_eq_zero_iff.mp e).1
    have step : notifySignal ⟨i, .active old nz, bound, blocked⟩ badge =
        ⟨⟨i, .active (old ||| badge) both, bound, blocked⟩, none⟩ := by
      simp only [notifySignal, NotificationState.ofWord, both, ↓reduceDIte]
    rw [step]
    refine one_shape active? (by decide) old 0 0 (fun _ => no_facts) (fun w rep => ?_) rfl
    obtain ⟨fits, others, perm, cells⟩ := rep
    refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others, perm, ?_⟩⟩
    have word : (symOr (.var 6) (.var 2)).den
        (vars lay badge ⟨i, .active old nz, bound, blocked⟩ old 0 0) = old ||| badge :=
      or_word old badge
    simp only [heapDen, symObj, List.map_cons, SCell.den, word] at h
    exact h
  | waiting t ts =>
    -- The woken thread leaves the queue, so its link joins the unqueued ones.
    have moved (others : List ThreadId) (obj : List Cell) (w' : UmemView)
        (h : CellsSat ((obj ++ [⟨7, lay.link t, 0⟩]) ++ (chain lay ts 0 ++ unqueued lay others)) w') :
        CellsSat (obj ++ (chain lay ts 0 ++ unqueued lay (t :: others))) w' :=
      h.perm (insert_link obj (chain lay ts 0) (unqueued lay others) _)
    have queue (others : List ThreadId) : (ts ++ t :: others).Perm (t :: ts ++ others) :=
      List.perm_middle
    have flag : (blocked && bound != some t) = if bound = some t then false else blocked := by
      by_cases e : bound = some t <;> simp [e]
    have fact (fits : Fits threads ⟨i, .waiting t ts, bound, blocked⟩) (small : t + 1 < 2 ^ 64) :
        BitVec.ult (evalBvBin .bitXor (threadWord? bound) (threadWord t)) 1 = true ↔
          bound = some t := by
      rw [xor_zero_iff]
      exact ⟨threadWord?_injective (b := some t) fits.bound
        (fun u hu => by cases hu; exact small), fun e => by rw [e]; rfl⟩
    by_cases have₀ : threads = [] ∨ t ∉ threads
    · -- nothing represents an object whose queue is outside the thread table
      intro s own frame total rep
      obtain ⟨_, others, perm, _⟩ := rep
      have inside : t ∈ threads := perm.mem_iff.mp (List.mem_append_left _ (List.mem_cons_self ..))
      rcases have₀ with rfl | out
      · cases inside
      · exact absurd inside out
    have member : t ∈ threads := Decidable.not_not.mp fun h => have₀ (.inr h)
    cases ts with
    | nil =>
      by_cases isBound : bound = some t
      · subst isBound
        refine one_shape (queue? true true) (by decide) (threadWord t) 0 0 (fun fits => ?_)
          (fun w rep => ?_) rfl
        · exact one_fact ((fact fits (fits.threads t member)).mpr rfl)
        · obtain ⟨fits, others, perm, cells⟩ := rep
          refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, t :: others,
            (queue others).trans perm, ?_⟩⟩
          have out := moved others (objCells lay ⟨i, .idle, some t, false⟩) w' h
          have f : (blocked && some t != some t) = false := by simp
          simp only [notifySignal, f]
          exact out
      · refine one_shape (queue? true false) (by decide) (threadWord t) 0 0 (fun fits => ?_)
          (fun w rep => ?_) rfl
        · exact one_fact (fun h => isBound ((fact fits (fits.threads t member)).mp h))
        · obtain ⟨fits, others, perm, cells⟩ := rep
          refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, t :: others,
            (queue others).trans perm, ?_⟩⟩
          have out := moved others (objCells lay ⟨i, .idle, bound, blocked⟩) w' h
          rw [ite_eq_right isBound] at flag
          simp only [notifySignal, flag]
          exact out
    | cons u us =>
      have later (fits : Fits threads ⟨i, .waiting t (u :: us), bound, blocked⟩)
          (h : u ∈ threads) : ¬BitVec.ult (threadWord u) 1 = true :=
        fun z => threadWord_ne_zero (fits.threads u h) ((zero_iff _).mp z)
      by_cases inside : u ∈ threads
      case neg =>
        intro s own frame total rep
        obtain ⟨_, others, perm, _⟩ := rep
        exact absurd (perm.mem_iff.mp (List.mem_append_left _ (.tail _ (.head _)))) inside
      have tail : (t :: u :: us).getLast? = (u :: us).getLast? := by simp
      by_cases isBound : bound = some t
      · subst isBound
        refine one_shape (queue? false true) (by decide) (threadWord t) (threadWord u)
          (threadWord? (u :: us).getLast?) (fun fits => ?_) (fun w rep => ?_) rfl
        · exact cons_fact ((fact fits (fits.threads t member)).mpr rfl) (one_fact (later fits inside))
        · obtain ⟨fits, others, perm, cells⟩ := rep
          simp only [objCells, NotificationObj.waitQueue, tail] at cells
          refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, t :: others,
            (queue others).trans perm, ?_⟩⟩
          have out := moved others (objCells lay ⟨i, .waiting u us, some t, false⟩) w' h
          have f : (blocked && some t != some t) = false := by simp
          simp only [notifySignal, f]
          exact out
      · refine one_shape (queue? false false) (by decide) (threadWord t) (threadWord u)
          (threadWord? (u :: us).getLast?) (fun fits => ?_) (fun w rep => ?_) rfl
        · exact cons_fact (fun h => isBound ((fact fits (fits.threads t member)).mp h))
            (one_fact (later fits inside))
        · obtain ⟨fits, others, perm, cells⟩ := rep
          simp only [objCells, NotificationObj.waitQueue, tail] at cells
          refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, t :: others,
            (queue others).trans perm, ?_⟩⟩
          have out := moved others (objCells lay ⟨i, .waiting u us, bound, blocked⟩) w' h
          rw [ite_eq_right isBound] at flag
          simp only [notifySignal, flag]
          exact out

theorem notifyWait_heap (lay : Layout) (threads : List ThreadId) (o : NotificationObj)
    (caller : ThreadId) (known : caller ∈ threads) (awake : caller ∉ o.waitQueue) :
    Computes "caller" waitProg lay threads (threadWord caller) o (notifyWait o caller) := by
  obtain ⟨idle?, queue?, active?⟩ := wait_checked
  -- The caller's link is one of the unqueued ones.
  have free {others : List ThreadId} (perm : (o.waitQueue ++ others).Perm threads) :
      others.Perm (caller :: others.erase caller) := by
    rcases List.mem_append.mp (perm.mem_iff.mpr known) with h | h
    · exact absurd h awake
    · exact List.perm_cons_erase h
  obtain ⟨i, state, bound, blocked⟩ := o
  cases state with
  | idle =>
    refine one_shape idle? (by decide) 0 0 0 (fun _ => no_facts) (fun w rep => ?_) rfl
    obtain ⟨fits, others, perm, cells⟩ := rep
    refine ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others.erase caller,
      (free perm).symm.trans perm, ?_⟩⟩
    exact h.perm (List.Perm.append_left _ ((free perm).map _))
  | active word nz =>
    refine one_shape active? (by decide) word 0 0 (fun _ => no_facts) (fun w rep => ?_) rfl
    obtain ⟨fits, others, perm, cells⟩ := rep
    exact ⟨_, cells, fun w' h => ⟨⟨fits.id, fits.threads, fits.bound⟩, others, perm, h⟩⟩
  | waiting t ts =>
    obtain ⟨front, last, split⟩ : ∃ front last, t :: ts = front ++ [last] :=
      ⟨_, _, (List.dropLast_concat_getLast (List.cons_ne_nil t ts)).symm⟩
    have lastWord : (t :: ts).getLast? = some last := by rw [split]; exact List.getLast?_concat
    have lastNew : (t :: (ts ++ [caller])).getLast? = some caller :=
      List.getLast?_concat (l := t :: ts)
    have links : chain lay (t :: ts) 0 =
        chain lay front (threadWord last) ++ [⟨7, lay.link last, 0⟩] := by
      rw [split, chain_append]
    have linksNew : chain lay (t :: (ts ++ [caller])) 0 =
        chain lay front (threadWord last) ++
          [⟨7, lay.link last, threadWord caller⟩, ⟨7, lay.link caller, 0⟩] := by
      show chain lay ((t :: ts) ++ [caller]) 0 = _
      rw [split, chain_append, chain_append, List.append_assoc]
      rfl
    refine one_shape queue? (by decide) (threadWord t) 0 (threadWord last) (fun _ => no_facts)
      (fun w rep => ?_) rfl
    obtain ⟨fits, others, perm, cells⟩ := rep
    refine ⟨chain lay front (threadWord last) ++ unqueued lay others, ?_, fun w' h =>
      ⟨⟨fits.id, fits.threads, fits.bound⟩, others.erase caller, ?_, ?_⟩⟩
    · simp only [objCells, NotificationObj.waitQueue, lastWord, links] at cells
      rw [List.append_assoc (chain lay front _)] at cells
      exact cells.perm (insert_link _ _ _ _).symm
    · refine .trans ?_ perm
      show ((t :: ts) ++ [caller] ++ others.erase caller).Perm ((t :: ts) ++ others)
      rw [List.append_assoc]
      exact List.Perm.append_left _ (free perm).symm
    · show CellsSat (objCells lay ⟨i, .waiting t (ts ++ [caller]), bound, blocked⟩ ++
        (chain lay (t :: (ts ++ [caller])) 0 ++ unqueued lay (others.erase caller))) w'
      simp only [objCells, NotificationObj.waitQueue, lastNew, linksNew]
      rw [List.append_assoc (chain lay front _)]
      let object := heapDen (vars lay (threadWord caller) ⟨i, .waiting t ts, bound, blocked⟩
        (threadWord t) 0 (threadWord last))
        (symObj (.lit 1) (.lit 0) (.var 6) (.var 2) (.var 4))
      refine CellsSat.perm (CellsSat.perm h (insert_link object _ _
        ⟨7, lay.link last, threadWord caller⟩)) ?_
      exact List.Perm.append_left object (List.Perm.append_left _ (.cons _ ((free perm).map _)))

/-- Both programs in a row: a thread that waits on an idle notification and is
then signalled is woken with the signalled badge, and the heap is back to
representing the object it started from. -/
theorem wait_then_signal (lay : Layout) (threads : List ThreadId) (id : Nat)
    (bound : Option ThreadId) (caller : ThreadId) (badge : BitVec 64) (known : caller ∈ threads)
    (s : MachineState) (own frame total : UmemView)
    (rep : Represents lay threads ⟨id, .idle, bound, false⟩ own) (meter : 24 ≤ s.meter)
    (split : viewOp own frame = some total) (real : concreteUmemHeapModel.realizes s total) :
    ∃ s₁ s₂ own₂ total₂,
      runProg (scope "caller") waitProg resTy (args lay (threadWord caller) "caller") s =
        some (.ok (wakeVal none) s₁) ∧
      runProg (scope "badge") signalProg resTy (args lay badge "badge") s₁ =
        some (.ok (wakeVal (some (caller, badge))) s₂) ∧
      viewOp own₂ frame = some total₂ ∧ concreteUmemHeapModel.realizes s₂ total₂ ∧
      concreteUmemHeapModel.intact frame s s₂ ∧
      Represents lay threads ⟨id, .idle, bound, false⟩ own₂ := by
  obtain ⟨s₁, own₁, total₁, run₁, split₁, real₁, intact₁, spent, rep₁⟩ :=
    notifyWait_heap lay threads ⟨id, .idle, bound, false⟩ caller known (fun h => nomatch h)
      s own frame total rep (Nat.le_trans (by decide) meter) split real
  obtain ⟨s₂, own₂, total₂, run₂, split₂, real₂, intact₂, _, rep₂⟩ :=
    notifySignal_heap lay threads _ badge s₁ own₁ frame total₁ rep₁ (by omega) split₁ real₁
  exact ⟨s₁, s₂, own₂, total₂, run₁, run₂, split₂, real₂, concrete_intact_trans intact₁ intact₂, rep₂⟩

/-- Such heaps exist: three threads and an idle notification on a machine with
plain memory. -/
theorem represented_machine : ∃ (s : MachineState) (own : UmemView),
    Represents ⟨0x1000, 0x2000⟩ [1, 2, 3] ⟨9, .idle, some 2, false⟩ own ∧
      concreteUmemHeapModel.realizes s own ∧ s.meter = 24 := by
  let cells := objCells ⟨0x1000, 0x2000⟩ ⟨9, .idle, some 2, false⟩ ++
    unqueued ⟨0x1000, 0x2000⟩ [1, 2, 3]
  obtain ⟨own, joined⟩ : ∃ own, joinAtoms (cells.map .word) = some own :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have sat : CellsSat cells own := Owns.of_join (by decide +kernel) joined
  let s : MachineState :=
    { pc := 0, regs := fun _ => 0, transcript := [], squeezeCursor := 0, meter := 24
      mem := fun _ a => ((cells.find? (·.addr == a)).map Cell.val).getD 0 }
  refine ⟨s, own, ⟨⟨by decide, by decide, fun t h => ?_⟩, [1, 2, 3], .refl _, sat⟩,
    sat.realized (show ∀ c ∈ cells, _ by decide +kernel), rfl⟩
  cases h
  decide

end Aul4.NotificationHeap
