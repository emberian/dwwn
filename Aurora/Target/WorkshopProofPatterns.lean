module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/

public import Aurora.Exec.FlatMerkle384
public import Aurora.Exec.CircuitExample
public import Aurora.Exec.CircuitSecurity
public import Aurora.Proof.ArbitraryVkTreePcd
public import Aurora.Proof.ProvableCircuit.Separation
public import Aurora.Prob.OwlAgility.SaltedRows
import all Aurora.Prob.OwlAgility.SaltedRows
public import Aurora.Protocol.Custody.PuncturableTickets
public import Aurora.Mounts.JauneEvmMount.SkewBlockCfg
public import Aurora.Mounts.JauneEvmMount.Runtime.KeccakKats
public import Aurora.Mounts.SvmMount.SkewCfgLower
public import Aurora.Target.AgaveBytes

/-!
# Proof patterns for openings, mirror games and receipt consumers

A located exception retains its finite log. Probability claims specify the
experiment and the observer. The machine laws cover one frame or invocation.
-/

set_option autoImplicit false

public section
namespace Aurora.Target.WorkshopProofPatterns

/-! ## Located openings

A verifier may share a node call among many paths. The relation below
projects just the calls on one route from either log. The two logs may
have different lengths, sharing patterns and order. -/
namespace Merkle

open Aurora.Prelude Aurora.Exec Aurora.Proof.MBP
open Aurora.Proof.ProvableCircuit (cubeIndex)

abbrev Input (V D : Type) := Sum (Nat × V) (Nat × Nat × D × D)

variable {V D : Type} (compress : Input V D → D)

@[expose] def site : Input V D → Nat × Nat
  | .inl (i,_) => (0,i)
  | .inr (h,p,_) => (h,p)

/-- Level one is immediately above the leaves. -/
@[expose] def parentInput (level i : Nat) (d s : D) : Input V D :=
  .inr (level+1,i/2,if i % 2 = 0 then (d,s) else (s,d))

@[expose] def route (log : List (Input V D)) (root : D) :
    Nat → Nat → Nat → D → Prop
  | 0, _, i, d => i = 0 ∧ d = root
  | h+1, level, i, d => ∃ s,
    parentInput level i d s ∈ log ∧
      route log root h (level+1) (i/2) (compress (parentInput level i d s))

@[expose] def Opens (log : List (Input V D)) (root : D) (h i : Nat) (v : V) : Prop :=
  .inl (i,v) ∈ log ∧ route compress log root h 0 i (compress (.inl (i,v)))

@[expose] def Located (left right : List (Input V D)) : Prop :=
  ∃ x ∈ left, ∃ y ∈ right, site x = site y ∧ x ≠ y ∧ compress x = compress y

private theorem route_pair [DecidableEq D] (l r : List (Input V D)) (root : D)
    (h level i : Nat) (a b : D) (ne : a ≠ b)
    (ha : route compress l root h level i a) (hb : route compress r root h level i b) :
    Located compress l r := by
  induction h generalizing level i a b with
  | zero => exact False.elim (ne (ha.2.trans hb.2.symm))
  | succ h ih =>
    obtain ⟨s,hl,al⟩ := ha
    obtain ⟨t,hr,br⟩ := hb
    by_cases eq : compress (parentInput level i a s) = compress (parentInput level i b t)
    · refine ⟨_,hl,_,hr,rfl,?_,eq⟩
      intro same
      by_cases bit : i % 2 = 0
      · simp only [parentInput, bit, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at same
        exact ne same.2.2.1
      · simp only [parentInput, bit, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq] at same
        exact ne same.2.2.2
    · exact ih _ _ _ _ eq al br

/-- Same height and index in two independently supplied opening logs.
A noninjective leaf encoding is charged at the leaf itself. -/
theorem located_openings [DecidableEq D] (l r : List (Input V D))
    (root : D) (h i : Nat) (a b : V) (ne : a ≠ b)
    (ha : Opens compress l root h i a) (hb : Opens compress r root h i b) :
    ∃ x ∈ l, ∃ y ∈ r, site x = site y ∧ x ≠ y ∧ compress x = compress y := by
  by_cases eq : compress (.inl (i,a)) = compress (.inl (i,b))
  · exact ⟨_,ha.1,_,hb.1,rfl,fun e => ne (congrArg Prod.snd (Sum.inl.inj e)),eq⟩
  · exact route_pair compress l r root h 0 i _ _ eq ha.2 hb.2

/-- Check a path against the recorded calls, allowing a cache hit to
reuse a call anywhere in the log. Each step consumes one sibling. -/
@[expose] def checkRoute [DecidableEq V] [DecidableEq D]
    (log : List (Input V D)) (root : D) : List D → Nat → Nat → D → Bool
  | [], _, i, d => decide (i = 0 ∧ d = root)
  | s::ss, level, i, d =>
    let x := parentInput (V := V) level i d s
    decide (x ∈ log) && checkRoute log root ss (level+1) (i/2) (compress x)

private theorem checked_route [DecidableEq V] [DecidableEq D]
    (log : List (Input V D)) (root : D) (ss : List D) (level i : Nat) (d : D)
    (ok : checkRoute compress log root ss level i d = true) :
    route compress log root ss.length level i d := by
  induction ss generalizing level i d with
  | nil =>
    change i = 0 ∧ d = root
    exact of_decide_eq_true ok
  | cons s ss ih =>
    obtain ⟨seen,next⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨s,of_decide_eq_true seen,ih _ _ _ next⟩

/-- The array index is checked before reading a leaf. Neither the height
nor the observed value is supplied by the sibling list. -/
@[expose] def verifyAt [DecidableEq V] [DecidableEq D] (root : D) (h i : Nat)
    (a : Array V) (log : List (Input V D)) (ss : List D) : Bool :=
  match a[i]? with
  | none => false
  | some v => decide (a.size = 2^h ∧ ss.length = h ∧ .inl (i,v) ∈ log) &&
      checkRoute compress log root ss 0 i (compress (.inl (i,v)))

private theorem checked_opening [DecidableEq V] [DecidableEq D] (root : D) (h i : Nat)
    (a : Array V) (log : List (Input V D)) (ss : List D)
    (ok : verifyAt compress root h i a log ss = true) :
    ∃ v, a[i]? = some v ∧ Opens compress log root h i v := by
  unfold verifyAt at ok
  split at ok
  · contradiction
  · rename_i v read
    obtain ⟨shape,good⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,sz,mem⟩ := of_decide_eq_true shape
    exact ⟨v,read,mem,sz ▸ checked_route compress log root ss 0 i _ good⟩

theorem verified_arrays [DecidableEq V] [DecidableEq D] (root : D) (h i : Nat)
    (a b : Array V) (l r : List (Input V D)) (p q : List D)
    (left : verifyAt compress root h i a l p = true)
    (right : verifyAt compress root h i b r q = true) (ne : a[i]? ≠ b[i]?) :
    ∃ x ∈ l, ∃ y ∈ r, site x = site y ∧ x ≠ y ∧ compress x = compress y := by
  obtain ⟨v,ha,va⟩ := checked_opening compress root h i a l p left
  obtain ⟨w,hb,wb⟩ := checked_opening compress root h i b r q right
  exact located_openings compress l r root h i v w
    (fun e => ne (ha.trans ((congrArg some e).trans hb.symm))) va wb


/-- A full table opening binds all multilinear evaluations at once.
This applies separately to each word, host or pointer column. -/
theorem mle_binding [DecidableEq D] [DecidableEq V] (C : CommRingModel V) {m : Nat}
    (l r : List (Input V D)) (root : D) (f g : (Fin m → Bool) → V)
    (opened : ∀ j, Opens compress l root m (cubeIndex j) (f j) ∧
      Opens compress r root m (cubeIndex j) (g j)) :
    (∀ z, mle C f z = mle C g z) ∨ Located compress l r := by
  by_cases bad : Located compress l r
  · exact .inr bad
  have eq : f = g := by
    funext j
    exact Decidable.of_not_not fun ne => bad
      (located_openings compress l r root m _ _ _ ne (opened j).1 (opened j).2)
  exact .inl fun z => congrArg (fun t => mle C t z) eq

/-- Direct specialization to the compiled frontier. Even two different
multiproofs can be compared against one cached tree. Their schedules only
have to overlap at the disputed index. -/
theorem steiner_binding (H : Steiner384.Hash) (t : FlatMerkleTree384) (valid : t.Valid H)
    (a b : Array Digest384) (p q : SteinerMultiproof384)
    (hp : p.height = t.height) (hq : q.height = t.height)
    (left : verifySteiner384SinglePass H t.root a p = true)
    (right : verifySteiner384SinglePass H t.root b q = true)
    (i j : Nat) (hi : i < p.indices.size) (hj : j < q.indices.size)
    (same : p.indices[i] = q.indices[j]) (ne : a.getD i default ≠ b.getD j default) :
    CollisionBetween H t.calls
      (steiner384Calls H t.root a p ++ steiner384Calls H t.root b q) := by
  rcases verifySteiner384SinglePass_binding_pointed H t valid a p hp left i hi with ea | col
  · rcases verifySteiner384SinglePass_binding_pointed H t valid b q hq right j hj with eb | col
    · rw [hp,same] at ea
      rw [hq] at eb
      exact False.elim (ne (ea.trans eb.symm))
    · exact col.mono (fun _ e => e) (fun _ e => List.mem_append_right _ e)
  · exact col.mono (fun _ e => e) (fun _ e => List.mem_append_left _ e)

@[expose] def sampleHash : Input Nat Nat → Nat
  | .inl (_,v) => v
  | .inr (_,_,x,y) => x + y

@[expose] def sampleLog (a b : Nat) : List (Input Nat Nat) :=
  [.inl (0,a), .inl (1,b), .inr (1,0,a,b)]

theorem array_witness :
    verifyAt sampleHash 7 1 1 #[2,5] (sampleLog 2 5) [2] = true ∧
    verifyAt sampleHash 7 1 1 #[4,3] (sampleLog 4 3) [4] = true ∧
    route sampleHash (sampleLog 2 5) 7 1 0 1 5 ∧
    route sampleHash (sampleLog 4 3) 7 1 0 1 3 := by
  exact ⟨by decide,by decide,⟨2,.tail _ (.tail _ (.head _)),rfl,rfl⟩,
    ⟨4,.tail _ (.tail _ (.head _)),rfl,rfl⟩⟩

theorem located_witness :
    Opens sampleHash (sampleLog 2 5) 7 1 1 5 ∧
    Opens sampleHash (sampleLog 4 3) 7 1 1 3 ∧
    Located sampleHash (sampleLog 2 5) (sampleLog 4 3) := by
  have a : Opens sampleHash (sampleLog 2 5) 7 1 1 5 :=
    ⟨.tail _ (.head _),2,.tail _ (.tail _ (.head _)),rfl,rfl⟩
  have b : Opens sampleHash (sampleLog 4 3) 7 1 1 3 :=
    ⟨.tail _ (.head _),4,.tail _ (.tail _ (.head _)),rfl,rfl⟩
  exact ⟨a,b,located_openings _ _ _ _ _ _ _ _ (by decide : 5 ≠ 3) a b⟩

@[expose] def audit : Bool :=
  let d : Digest384 := ⟨1,2,3,4,5,6⟩
  let H : Steiner384.Hash := fun _ y => y
  let p : SteinerMultiproof384 := ⟨1,#[0,1],#[]⟩
  let q : SteinerMultiproof384 := ⟨1,#[0],#[d]⟩
  verifyAt sampleHash 7 1 1 #[2,5] (sampleLog 2 5) [2] &&
    verifyAt sampleHash 7 1 1 #[4,3] (sampleLog 4 3) [4] &&
    !verifyAt sampleHash 7 1 1 #[2,5] ((sampleLog 2 5).take 2) [2] &&
    verifySteiner384SinglePass H d #[default,d] p &&
    verifySteiner384SinglePass H d #[d] q &&
    steiner384Calls H d #[default,d] p == [(default,d)] &&
    steiner384Calls H d #[d] q == [(d,d)] &&
    !verifySteiner384SinglePass H d #[d] { q with auxHashes := #[d,d] }

end Merkle

/-! ## Mirror expansion and conditional tags

The public interface is a classical random oracle. A coalition test can
adapt its next address to every answer. One planted check is one Boolean
constraint, so a mirror checking several bits occupies several positions.
All free shares are included in the observation. -/
namespace Mirror
open Aurora.Prob.FinProb Aurora.Prob.OwlAgility
open Aurora.Prob.OwlAgility.SaltedRows

variable {n d r depth k qRo qKey : Nat}

abbrev Game (n d r : Nat) := OracleComp (PrfRoIn n d) (PrfRoOut n d r) Bool

/-- Replace the same mirror on every read. Calls on the public interface
remain public, even when they use the replaced mirror's address. -/
@[expose] def replace (m : Fin d) (fresh : Fin r) : Game n d r → Game n d r
  | .pure b => .pure b
  | .query (.inl i) cont =>
    if i = m then replace m fresh (cont fresh)
    else .query (.inl i) (fun y => replace m fresh (cont y))
  | .query (.inr p) cont => .query (.inr p) (fun y => replace m fresh (cont y))

theorem replace_budget (m : Fin d) (fresh : Fin r) (t : Game n d r)
    (b : OracleBudget) (budget : WithinBudget b t) : WithinBudget b (replace m fresh t) := by
  induction budget with
  | pure => exact .pure _ _
  | queryLeft i cont _ ih =>
    change WithinBudget _ (if i = m then replace m fresh (cont fresh)
      else OracleComp.query (.inl i) (fun y => replace m fresh (cont y)))
    split
    · exact withinBudget_mono (ih fresh) (Nat.le_succ _) (Nat.le_refl _)
    · exact .queryLeft i _ ih
  | queryRight p cont _ ih => exact .queryRight p _ ih

/-- Give the test its entire side tape before the first adaptive query.
This may jointly sample payment, sender randomness and a replacement
key with its error. The hidden root and public oracle are sampled
independently of those coins. -/
theorem expand_pseudorandom {Side : Type} (hn : 0 < n) (hd : 0 < d) (hr : 0 < r)
    (side : SampleDist Side) (testOf : Side → Game n d r)
    (budget : ∀ u, WithinBudget ⟨qKey,qRo⟩ (testOf u)) :
    QProb.le (SampleDist.tv
      (side.bind fun u => (realSeededRoPrf n d r hn hr).evalDist (testOf u))
      (side.bind fun u => (idealIndepRoPrf n d r hr).evalDist (testOf u)))
      (roPrfAdvBound qRo n hn) := by
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun u _ => ?_
  exact roPrf_tv_le_of_withinBudget n d r hn hd hr qKey qRo _ (budget u)


/-- Expansion with an already independent mirror in both experiments.
The other keys share the secret row in the real game, and are an
independent random function in the ideal game. -/
theorem prf_expand_others (hn : 0 < n) (hr : 0 < r) (m : Fin d) (t : Game n d r)
    (budget : WithinBudget ⟨qKey,qRo⟩ t) :
    QProb.le (SampleDist.tv
      ((uniformFin r hr).bind fun u =>
        (realSeededRoPrf n d r hn hr).evalDist (replace m u t))
      ((uniformFin r hr).bind fun u =>
        (idealIndepRoPrf n d r hr).evalDist (replace m u t)))
      (roPrfAdvBound qRo n hn) := by
  exact expand_pseudorandom hn (Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt) hr
    (uniformFin r hr) (fun u => replace m u t) (fun u => replace_budget m u t _ budget)

open Aurora.Protocol.CustodyAndSettlement (TicketCoPath ticketBranch)

/-- Place the challenged position first in the schedule. The released
co-path carries the direction and sibling seed at every position. These
seeds come from independently salted calls to the same public oracle. -/
@[expose] def siblings (bits : Fin depth → Bool) (v : Fin depth → Fin n) : TicketCoPath n :=
  (Aurora.Proof.MBP.finRange depth).map fun i => (bits i,v i)

/-- Replace just the first undisclosed sibling by a fresh seed. The
other siblings are still computed with the observer's public oracle.
The tighter single-step cost is (qRo + depth - 1)/n. -/
theorem one_seed (hn : 0 < n) (bits : Fin (depth+1) → Bool)
    (A : TicketCoPath n → Test 0 n 2 n)
    (budget : ∀ cp, WithinBudget ⟨0,qRo⟩ (A cp)) :
    let address := fun i => ticketBranch (!(bits i))
    let view := fun v => A (siblings bits v)
    QProb.le (SampleDist.tv (realAll hn hn address view)
      ((uniformFin n hn).bind fun y =>
        realAll hn hn (fun i => address i.succ) (fun v => view (prepend y v))))
      (roPrfAdvBound ((depth+1) * qRo + (depth+1) * (depth+1+1) / 2) n hn) := by
  intro address view
  refine QProb.le_trans
    (SaltedRows.first_hop hn (by decide) hn address view (q := qRo) (fun _ => budget _)) ?_
  change (qRo + depth) * n ≤ ((depth+1) * qRo + (depth+1) * (depth+1+1) / 2) * n
  apply Nat.mul_le_mul_right
  rw [Nat.succ_mul depth qRo, Nat.mul_succ (depth+1) (depth+1),
      Nat.mul_succ (depth+1) depth]
  omega


/-- One independent hidden salt per co-path position. The consumer gets
the whole vector and can spend one additional public query on the
replaced mirror. Payload addresses may coincide. -/
theorem co_path (hn : 0 < n) (hd : 0 < d) (hr : 0 < r)
    (address : Fin depth → Fin d) (A : Observer depth n d r)
    (budget : ∀ v, WithinBudget ⟨0,qRo+1⟩ (A v)) :
    QProb.le (SampleDist.tv (realAll hn hr address A) (idealAll hr A))
      (roPrfAdvBound (depth * qRo + depth * (depth + 1) / 2) n hn) := by
  have e : depth * (qRo+1) + depth * (depth-1) / 2 =
      depth * qRo + depth * (depth+1) / 2 := by
    cases depth with
    | zero => simp
    | succ j =>
      rw [Nat.mul_succ _ qRo,Nat.succ_sub_one,Nat.mul_succ (j+1) (j+1),
        Nat.mul_succ (j+1) j]
      omega
  rw [← e]
  exact tv_le_untagged hn hd hr address A budget

abbrev Pair (k : Nat) := RandomTape k × RandomTape k

/-- The header fixes the check offsets. The mask bits are independent. -/
@[expose] def plant (header mask : RandomTape k) : RandomTape k :=
  fun i => header i != mask i

@[expose] def matchesBits : {k : Nat} → RandomTape k → RandomTape k → Bool
  | 0, _, _ => true
  | _+1, a, b => (a 0 == b 0) && matchesBits (fun i => a i.succ) (fun i => b i.succ)

private theorem unique_match (a : RandomTape k) :
    (allTapes k).filter (matchesBits a) = [a] := by
  induction k with
  | zero =>
    have e : ((fun i : Fin 0 => Fin.elim0 i) : RandomTape 0) = a := funext fun i => Fin.elim0 i
    exact congrArg (fun x => [x]) e
  | succ j ih =>
    let rest : RandomTape j := fun i => a i.succ
    have e : consTape (a 0) rest = a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have step (b : Bool) :
        ((allTapes j).map (consTape b)).filter (matchesBits a) =
          if a 0 = b then [consTape b rest] else [] := by
      rw [List.filter_map]
      change ((allTapes j).filter (fun t => (a 0 == b) && matchesBits rest t)).map _ = _
      by_cases hb : a 0 = b
      · simp only [hb, beq_self_eq_true, Bool.true_and, ih rest, List.map_singleton, ↓reduceIte]
      · have empty : (allTapes j).filter (fun _ => false) = [] :=
          List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
        simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_and, empty, List.map_nil,
          ite_eq_right hb]
    rw [allTapes, List.filter_append, step, step]
    cases bit : a 0 <;> rw [bit] at e <;> simp only [e, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, List.nil_append, List.append_nil]

@[expose] def planted (header : RandomTape k) : List (Pair k) :=
  (allTapes k).map fun m => (m, plant header m)

@[expose] def uniformPairs (k : Nat) : List (Pair k) :=
  (allTapes k).flatMap fun m => (allTapes k).map (m, ·)

@[expose] def conditioned (header : RandomTape k) : List (Pair k) :=
  (uniformPairs k).filter fun p => matchesBits (plant header p.1) p.2

/-- Exact conditioning, including the visible masks. Every kept view
occurs with its original multiplicity. The acceptance rate is 2^(-k). -/
theorem conditional_uniform (header : RandomTape k) :
    conditioned header = planted header ∧
      (uniformPairs k).length = 2^k * (conditioned header).length := by
  have count (ms : List (RandomTape k)) :
      (ms.flatMap fun m => (allTapes k).map (m, ·)).length = ms.length * 2^k := by
    induction ms with
    | nil => exact (Nat.zero_mul _).symm
    | cons m ms ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,allTapes_length,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  have eq : conditioned header = planted header := by
    have kept (ms : List (RandomTape k)) :
        (ms.flatMap fun m => (allTapes k).map (m, ·)).filter
            (fun p => matchesBits (plant header p.1) p.2) =
          ms.map fun m => (m, plant header m) := by
      induction ms with
      | nil => rfl
      | cons m ms ih =>
        rw [List.flatMap_cons, List.filter_append, ih, List.filter_map]
        change ((allTapes k).filter (matchesBits (plant header m))).map _ ++ _ = _
        rw [unique_match]
        rfl
    exact kept _
  exact ⟨eq,by rw [eq,uniformPairs,count,planted,List.length_map,allTapes_length]⟩

@[expose] def samplePairs (xs : List (Pair k)) (pos : 0 < xs.length) : SampleDist (Pair k) :=
  ⟨xs.length,pos,xs.get⟩

theorem planted_pos (header : RandomTape k) : 0 < (planted header).length := by
  rw [planted,List.length_map,allTapes_length]
  exact Nat.pow_pos (by decide)

theorem conditioned_pos (header : RandomTape k) : 0 < (conditioned header).length := by
  rw [(conditional_uniform header).1]
  exact planted_pos header

/-- The view includes all masks, check bits and outside shares. An
additional test (for example, acceptance by a second recipient) may be
included in A. No conditioning on that further event takes place here. -/
theorem flag_hidden (hn : 0 < n) (hd : 0 < d) (hr : 0 < r)
    (header : RandomTape k) (address : Fin depth → Fin d)
    (A : Pair k → Observer depth n d r)
    (budget : ∀ p v, WithinBudget ⟨0,qRo⟩ (A p v)) :
    QProb.le (SampleDist.tv
      ((samplePairs (planted header) (planted_pos header)).bind fun p =>
        realAll hn hr address (A p))
      ((samplePairs (conditioned header) (conditioned_pos header)).bind fun p =>
        idealAll hr (A p)))
      (roPrfAdvBound (depth * qRo + depth * (depth + 1) / 2) n hn) := by
  have same : samplePairs (conditioned header) (conditioned_pos header) =
      samplePairs (planted header) (planted_pos header) := by
    have transport {xs ys : List (Pair k)} (h : xs = ys)
        (px : 0 < xs.length) (py : 0 < ys.length) :
        samplePairs xs px = samplePairs ys py := by subst ys; rfl
    exact transport (conditional_uniform header).1 _ _
  rw [same]
  refine sampleDist_tv_bind_le_of_pointwise _ _ _ _ fun p _ => ?_
  exact co_path hn hd hr address (A p) (qRo := qRo)
    (fun v => withinBudget_mono (budget p v) (Nat.le_refl _) (Nat.le_succ _))

/-- Two different mirror reads and one adaptive public query. -/
@[expose] def test : Game 8 2 8 :=
  .query (.inl 0) fun a => .query (.inl 1) fun b =>
    .query (.inr (a,1)) fun c => .pure ((fun x y : Fin 8 => x == y) b c)

@[expose] def testTag (p : Pair 2) : Observer 2 8 2 8 := fun v =>
  .query (.inr (v 0,1)) fun c =>
    .pure (((fun x y : Fin 8 => x == y) c (v 1)) && matchesBits (plant (fun _ => true) p.1) p.2)

theorem mirror_witness :
    WithinBudget ⟨2,1⟩ test ∧
    (∀ p v, WithinBudget ⟨0,1⟩ (testTag p v)) ∧
    (uniformPairs 2).length = 16 ∧ (conditioned (k := 2) (fun _ => true)).length = 4 ∧
    QProb.le (SampleDist.tv
      ((samplePairs (planted (fun _ => true)) (planted_pos _)).bind fun p =>
        realAll (by decide) (by decide) (fun i => i) (testTag p))
      ((samplePairs (conditioned (fun _ => true)) (conditioned_pos _)).bind fun p =>
        idealAll (by decide) (testTag p))) (roPrfAdvBound 5 8 (by decide)) := by
  have h : ∀ p v, WithinBudget ⟨0,1⟩ (testTag p v) :=
    fun _ _ => .queryRight _ _ fun _ => .pure _ _
  exact ⟨.queryLeft _ _ fun _ => .queryLeft _ _ fun _ => .queryRight _ _ fun _ => .pure _ _,
    h,rfl,rfl,flag_hidden (by decide) (by decide) (by decide) _ _ _ h⟩

@[expose] def audit : Bool :=
  let h : RandomTape 2 := fun i => i == 0
  let view := fun (p : Pair 2) => (p.1 0,p.1 1,p.2 0,p.2 1)
  let sample := fun (x : Fin 2) => if x == 0 then (3 : Fin 8) else 4
  let publicFn := fun (x : Fin 16) => if x == 5 then (4 : Fin 8) else 1
  (conditioned h).length == 4 && (conditioned h).map view == (planted h).map view &&
    runPrfOnTables sample publicFn (replace 0 2 test) &&
    !runPrfOnTables sample publicFn (replace 0 3 test)

end Mirror

/-! ## Three-term chained-block wiring

The committed table contains input and output bits. Each public equation
selects the current input, the previous output and a copied digest bit.
An absent term contributes zero. This also covers constant constraints,
expected output bits and all-zero padding rows. -/

namespace Wiring

open Aurora.Proof.MBP Aurora.Proof.JaggedRound Aurora.Proof.JaggedLayout
open Aurora.Proof.PresSquares (coinDraws mem_coinDraws play)
open Aurora.Proof.ProvableCircuit (countPairs conditional_count_rows tau_separation_bound tauPoint)

abbrev Wire (k : Nat) := Option (Fin k → Bool)

structure Row (R : Type) (k : Nat) where
  input : Wire k
  previous : Wire k
  copied : Wire k
  target : R

variable {R : Type} {n k : Nat} (C : CommRingModel R)

@[expose] def readWire (f : Table R k) : Wire k → R
  | none => C.zero
  | some x => f x

@[expose] def lhs (f : Table R k) (e : Row R k) : R :=
  C.add (C.add (readWire C f e.input) (readWire C f e.previous)) (readWire C f e.copied)

/-- The bit convention of the chained equation in a nontrivial binary field. -/
theorem chained_bit (binary : C.add C.one C.one = C.zero) (nz : C.one ≠ C.zero)
    (a b c d : Bool) :
    C.add (C.add (C.ofBool a) (C.ofBool b)) (C.ofBool c) = C.ofBool d ↔
      a = ((d != b) != c) := by
  have plus (x y : Bool) : C.add (C.ofBool x) (C.ofBool y) = C.ofBool (x != y) := by
    cases x <;> cases y
    · exact C.zero_add _
    · exact C.zero_add _
    · exact C.add_zero _
    · exact binary
  have inj (x y : Bool) : C.ofBool x = C.ofBool y ↔ x = y := by
    cases x <;> cases y
    · exact iff_of_true rfl rfl
    · exact iff_of_false (fun h => nz h.symm) Bool.false_ne_true
    · exact iff_of_false nz (fun h => Bool.false_ne_true h.symm)
    · exact iff_of_true rfl rfl
  rw [plus, plus, inj]
  cases a <;> cases b <;> cases c <;> cases d <;> decide

@[expose] def selectWire : Wire k → Table R k
  | none => fun _ => C.zero
  | some x => eqBasis C (C.ofBoolVec x)

@[expose] def coefficient (e : Row R k) : Table R k := fun x =>
  C.add (C.add (selectWire C e.input x) (selectWire C e.previous x))
    (selectWire C e.copied x)

/-- Repeated addresses contribute once per occurrence, including when two
occurrences cancel in characteristic two. -/
@[expose] def weights (rows : Table (Row R k) n) (r : Fin n → R) : Table R k :=
  fun x => cubeSum1 C fun i => C.mul (coefficient C (rows i) x) (eqBasis C r i)

private theorem exchange (g : Table (Table R k) n) :
    cubeSum1 C (fun i => cubeSum1 C (g i)) =
      cubeSum1 C (fun x => cubeSum1 C (fun i => g i x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cubeSum1, ih (fun i => g (consFin false i)), ih (fun i => g (consFin true i))]
    exact (cube_add C (fun x => cubeSum1 C (fun i => g (consFin false i) x))
      (fun x => cubeSum1 C (fun i => g (consFin true i) x))).symm

private theorem sum_neg (f : Table R n) :
    cubeSum1 C (fun i => C.neg (f i)) = C.neg (cubeSum1 C f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [cubeSum1, ih, C.ringNeg_add_distrib]

private theorem sum_zero (m : Nat) : cubeSum1 C (fun _ : Fin m → Bool => C.zero) = C.zero := by
  induction m with
  | zero => rfl
  | succ m ih => rw [cubeSum1, ih, C.zero_add]

private theorem selected (f : Table R k) (w : Wire k) :
    cubeSum1 C (fun x => C.mul (f x) (selectWire C w x)) = readWire C f w := by
  cases w with
  | none => simp only [selectWire, C.mul_zero, readWire, sum_zero]
  | some a =>
    have h := mle_agrees_on_bool C f a
    rw [mle_eq_cubeSum1] at h
    refine Eq.trans ?_ h
    exact congrArg (cubeSum1 C) (funext fun _ => C.mul_comm _ _)

@[expose] def defects (f : Table R k) (rows : Table (Row R k) n) : Table R n :=
  fun i => C.ringSub (lhs C f (rows i)) (rows i).target

/-- The verifier needs just the committed table's opening at the final
point. Both the weight table and the initial claim are public. -/
theorem rearrange (f : Table R k) (rows : Table (Row R k) n) (r : Fin n → R) :
    mle C (defects C f rows) r =
      C.ringSub (productSum C f (weights C rows r)) (mle C (fun i => (rows i).target) r) := by
  have h : productSum C f (weights C rows r) = mle C (fun i => lhs C f (rows i)) r := by
    simp only [productSum, weights, mul_cubeSum1, ← C.mul_assoc, mle_eq_cubeSum1]
    rw [exchange C (fun x i => C.mul (C.mul (f x) (coefficient C (rows i) x)) (eqBasis C r i))]
    apply congrArg (cubeSum1 C)
    funext i
    rw [cube_mul, C.mul_comm _ (eqBasis C r i)]
    simp only [coefficient, C.left_distrib, cube_add, selected, lhs]
  rw [h]
  simp only [defects, mle_eq_cubeSum1, Aurora.Prelude.CommRingModel.ringSub,
    C.left_distrib, C.ringMul_neg_right, cube_add, sum_neg]

abbrev Sender (R : Type) := List R → Transcript R → R × R

/-- Count only runs with a correct opening of f. The sender sees the full
separation tape and each completed sumcheck round. -/
@[expose] def accepts [DecidableEq R] (f : Table R k) (rows : Table (Row R k) n)
    (send : Sender R) (ts cs : List R) : Bool :=
  let r : Fin n → R := tauPoint C ts
  let p := play (send ts) cs
  checkProduct C (mle C (fun i => (rows i).target) r) (mle C (weights C rows r))
    p (mle C f (point C p))

/-- One violated equation costs at most n/|S| in separation and 2k/|S|
in adaptive product sumcheck, with independent uniform draws from S. -/
theorem affine_sumcheck_sound [DecidableEq R] (dom : Cancel C)
    (f : Table R k) (rows : Table (Row R k) n) (send : Sender R)
    (coins : List R) (nd : coins.Nodup)
    (failed : ∃ i, lhs C f (rows i) ≠ (rows i).target) :
    countPairs (coinDraws coins n) (coinDraws coins k) (accepts C f rows send) * coins.length ≤
      (n + 2 * k) * ((coinDraws coins n).length * (coinDraws coins k).length) := by
  obtain ⟨i, ne⟩ := failed
  have nz : defects C f rows i ≠ C.zero := fun h =>
    ne ((C.neg_unique h).trans (C.neg_neg _))
  refine conditional_count_rows _ _
    (fun ts => decide (mle C (defects C f rows) (tauPoint C ts) = C.zero))
    (accepts C f rows send) coins.length n (2 * k)
    (tau_separation_bound C dom _ ⟨i, nz⟩ coins nd) ?_
  intro ts _ clean
  let r : Fin n → R := tauPoint C ts
  let g := weights C rows r
  refine jaggedPcs_sumcheck_sound C dom f g (mle C g) (fun _ => rfl)
    (mle C (fun j => (rows j).target) r) ?_ (send ts) coins nd
  intro eq
  apply of_decide_eq_false clean
  rw [rearrange C f rows r]
  exact (congrArg (fun s => C.ringSub s (mle C (fun j => (rows j).target) r)) eq).trans
    (C.ringSub_self _)

/-- The strict threshold yields every equation, including the chain and
copy terms at the same bit. -/
theorem equations_of_acceptance [DecidableEq R] (dom : Cancel C)
    (f : Table R k) (rows : Table (Row R k) n) (send : Sender R)
    (coins : List R) (nd : coins.Nodup)
    (above : (n + 2 * k) * ((coinDraws coins n).length * (coinDraws coins k).length) <
      countPairs (coinDraws coins n) (coinDraws coins k) (accepts C f rows send) * coins.length) :
    ∀ i, lhs C f (rows i) = (rows i).target :=
  fun i => Decidable.of_not_not fun ne => Nat.not_le_of_lt above
    (affine_sumcheck_sound C dom f rows send coins nd ⟨i, ne⟩)

open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)

@[expose] def liftBits (row : Row Bool k) : Row GF192Word k :=
  ⟨row.input, row.previous, row.copied, gf192RingModel.ofBool row.target⟩

/-- Interpret the equations back on the committed bits, while sampling in
the full extension field or any duplicate-free subalphabet of it. -/
theorem chained_bits_of_acceptance (f : Table Bool k) (rows : Table (Row Bool k) n)
    (send : Sender GF192Word) (coins : List GF192Word) (nd : coins.Nodup)
    (above : (n + 2 * k) * ((coinDraws coins n).length * (coinDraws coins k).length) <
      countPairs (coinDraws coins n) (coinDraws coins k)
        (accepts gf192RingModel (gf192RingModel.ofBool ∘ f) (liftBits ∘ rows) send) * coins.length) :
    ∀ i, readWire gf2RingModel f (rows i).input =
      (((rows i).target != readWire gf2RingModel f (rows i).previous) !=
        readWire gf2RingModel f (rows i).copied) := by
  intro i
  have eq := equations_of_acceptance gf192RingModel Aurora.Exec.Circuit384.gf192_cancel
    (gf192RingModel.ofBool ∘ f) (liftBits ∘ rows) send coins nd above i
  have wire (w : Wire k) : readWire gf192RingModel (gf192RingModel.ofBool ∘ f) w =
      gf192RingModel.ofBool (readWire gf2RingModel f w) := by cases w <;> rfl
  simp only [lhs, Function.comp_apply, liftBits, wire] at eq
  have nz : gf192RingModel.one ≠ gf192RingModel.zero :=
    fun h => (show (1 : UInt64) ≠ 0 by decide) (congrArg GF192Word.w0 h)
  exact (chained_bit gf192RingModel (gf192RingModel.add_left_neg gf192RingModel.one)
    nz _ _ _ _).mp eq

@[expose] def honestSender (f : Table R k) (rows : Table (Row R k) n) : Sender R :=
  fun ts => honest C f (weights C rows (tauPoint C ts))

/-- Every ordered pair of tapes is accepted for correct wiring. -/
theorem honest_count [DecidableEq R] (f : Table R k) (rows : Table (Row R k) n)
    (coins : List R) (ok : ∀ i, lhs C f (rows i) = (rows i).target) :
    countPairs (coinDraws coins n) (coinDraws coins k)
      (accepts C f rows (honestSender C f rows)) =
      (coinDraws coins n).length * (coinDraws coins k).length := by
  have all (ts : List R) :
      (coinDraws coins k).filter (accepts C f rows (honestSender C f rows) ts) =
        coinDraws coins k := by
    apply List.filter_eq_self.mpr
    intro cs hc
    let r : Fin n → R := tauPoint C ts
    have z : mle C (defects C f rows) r = C.zero := by
      simp only [mle_eq_cubeSum1, defects, ok, C.ringSub_self, C.mul_zero, sum_zero]
    rw [rearrange] at z
    have h := jaggedPcs_sumcheck_complete C f (weights C rows r)
      (mle C (weights C rows r)) (fun _ => rfl) cs ((mem_coinDraws _ _ _).mp hc).1
    rw [(C.neg_unique z).trans (C.neg_neg _)] at h
    exact h
  unfold countPairs
  generalize coinDraws coins n = xs
  induction xs with
  | nil => rw [List.flatMap_nil, List.length_nil, Nat.zero_mul]
  | cons ts xs ih =>
    rw [List.flatMap_cons, all, List.length_append, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The two rows read distinct triples of a four-cell table. -/
@[expose] def exampleRows : Table (Row Int 2) 1 := fun i =>
  ⟨if headFin i then some (fun _ => true) else some (fun _ => false),
   some (consFin true (consFin false emptyFinVec)), some (consFin false (consFin true emptyFinVec)),
   if headFin i then 7 else 6⟩

@[expose] def exampleTable (first : Int) : Table Int 2 :=
  fun x => if headFin x then 2 else if headFin (tailFin x) then 3 else first

@[expose] def checkExamples (coins : List Int) : Bool :=
  let send := honestSender intRingModel (exampleTable 1) exampleRows
  let count := fun a => countPairs (coinDraws coins 1) (coinDraws coins 2)
    (accepts intRingModel (exampleTable a) exampleRows send)
  let limit := (1 + 2 * 2) * ((coinDraws coins 1).length * (coinDraws coins 2).length)
  decide (limit < count 1 * coins.length ∧ count 4 * coins.length ≤ limit)

private theorem examples_pass (coins : List Int) (nd : coins.Nodup)
    (wide : (1 + 2 * 2) * ((coinDraws coins 1).length * (coinDraws coins 2).length) <
      ((coinDraws coins 1).length * (coinDraws coins 2).length) * coins.length) :
    checkExamples coins = true := by
  unfold checkExamples
  dsimp only
  apply decide_eq_true
  constructor
  · have ok : ∀ i, lhs intRingModel (exampleTable 1) (exampleRows i) = (exampleRows i).target := by
      intro i
      simp only [lhs, exampleRows]
      cases headFin i <;> decide
    rw [honest_count intRingModel _ _ _ ok]
    exact wide
  · exact affine_sumcheck_sound intRingModel cancel_int (exampleTable 4) exampleRows
      (honestSender intRingModel (exampleTable 1) exampleRows) coins nd
      ⟨fun _ => false, by decide⟩

@[expose] def regression : Bool := checkExamples [0,1,2,3,4,5]

theorem affine_sumcheck_witness : regression = true :=
  examples_pass [0,1,2,3,4,5] (by decide) (by decide)

end Wiring

/-! ## Ordered batches of serialized circuit receipts -/

namespace Batch
open Aurora.Prelude (Digest384)
open Aurora.Exec Aurora.Exec.Circuit384 Aurora.Exec.FieldsSoA
open Aurora.Prob.FinProb
open Aurora.Proof.MBP (finRange)
open Aurora.Proof.Soundcalc (ExactRat)

structure Item where
  statement : CircuitDynamicStatement
  raw : ByteArray
  log : PreChallenge384

/-- Only the public statement and proof bytes enter verification. -/
@[expose] def Item.check (r : Item) := verifyCircuitBytes384 r.statement r.raw

@[expose] def verify (rs : List Item) := rs.all Item.check

/-- The extractor uses the root read from these bytes, with observations
ending at the commitment. An erasure cannot shorten the returned tuple. -/
@[expose] def Item.extract (r : Item) : Option CircuitDynamicWitness :=
  (decodeCircuit384 r.statement r.raw).bind fun p =>
    extractCircuitWitness384 r.statement p.root r.log

@[expose] def Item.lost (r : Item) := wireFailure r.statement r.log r.raw

@[expose] def KnownAt (rs : List Item) : Prop :=
  ∃ ws : List CircuitDynamicWitness, rs.map Item.extract = ws.map some ∧
    ws.length = rs.length ∧
    ∀ z ∈ rs.zip ws, ValidCircuitWitness z.1.statement z.2 = true

@[expose] def Headers (rs : List Item) : Prop :=
  ∀ r ∈ rs, ∃ p rest, decodeCircuit384 r.statement r.raw = some p ∧
    WitnessFree.bytesToWordsLEArray r.raw =
      some (Wire.magic :: (CircuitFS.words r.statement.digest ++ rest))

@[expose] def Charged (decoder : Scaled384.Decoder) (rs : List Item) : Prop :=
  ∃ r ∈ rs, ∃ p, decodeCircuit384 r.statement r.raw = some p ∧
    r.lost = true ∧ (AlgebraicCharge r.statement p r.log ∨
      RecursiveCharge r.statement p r.log decoder)

private theorem headers_of_verify (rs : List Item) (ok : verify rs = true) : Headers rs := by
  intro r hr
  obtain ⟨p,rd,_⟩ := (verifyCircuitBytes384_iff _ _).mp (List.all_eq_true.mp ok r hr)
  have parsed := rd
  unfold decodeCircuit384 at parsed
  split at parsed
  · obtain ⟨ws,hw,read⟩ := Option.bind_eq_some_iff.mp parsed
    obtain ⟨rest,h⟩ := Wire.readProof_header _ _ _ _ _ _ read
    exact ⟨p,rest,rd,hw.trans (congrArg some h)⟩
  · contradiction

private theorem known_of_clean (rs : List Item) (ok : verify rs = true)
    (clean : rs.any Item.lost = false) : KnownAt rs := by
  induction rs with
  | nil => exact ⟨[],rfl,rfl,fun _ h => nomatch h⟩
  | cons r rs ih =>
    rw [verify,List.all_cons] at ok
    obtain ⟨pass,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [List.any_cons] at clean
    obtain ⟨live,tail⟩ := Bool.or_eq_false_iff.mp clean
    obtain ⟨ws,got,len,valid⟩ := ih rest tail
    obtain ⟨p,rd,_⟩ := (verifyCircuitBytes384_iff _ _).mp pass
    unfold Item.lost wireFailure at live
    unfold Item.check at pass
    simp only [rd,pass,Bool.true_and] at live
    cases hw : extractCircuitWitness384 r.statement p.root r.log with
    | none => rw [hw] at live; contradiction
    | some w =>
      rw [hw,Option.map_some,Option.getD_some,Bool.not_eq_false'] at live
      refine ⟨w::ws,?_,congrArg Nat.succ len,?_⟩
      · have head : r.extract = some w := by rw [Item.extract,rd,Option.bind_some]; exact hw
        rw [List.map_cons,head,got,List.map_cons]
      · rw [List.zip_cons_cons,List.forall_mem_cons]
        exact ⟨live,valid⟩

/-- On a failed extraction, report the offending member, its decoded proof
and the algebraic round, missing table, or authenticated recursive event.
Every item, including that member, has the canonical statement header. -/
theorem decoded_batch (rs : List Item) (decoder : Scaled384.Decoder) (ok : verify rs = true) :
    Headers rs ∧ (KnownAt rs ∨ Charged decoder rs) := by
  refine ⟨headers_of_verify rs ok,?_⟩
  cases fail : rs.any Item.lost with
  | false => exact .inl (known_of_clean rs ok fail)
  | true =>
    obtain ⟨r,hr,hf⟩ := List.any_eq_true.mp fail
    have pass : verifyCircuitBytes384 r.statement r.raw = true := List.all_eq_true.mp ok r hr
    obtain ⟨p,rd,h⟩ := verifyCircuitBytes384_cover _ _ r.log decoder pass
    refine .inr ⟨r,hr,p,rd,hf,?_⟩
    apply h.resolve_left
    rintro ⟨w,hw,hv⟩
    simp only [Item.lost,wireFailure,rd,hw,Option.map_some,Option.getD_some,hv,
      Bool.not_true,Bool.and_false,Bool.false_eq_true] at hf

section
open Aurora.Proof.ArbitraryVkTreePcd

/-- Bind the ordered public statements to the leaves individually. This
keeps boundaries between adjacent variable-length statements. A bad merge
has a location in the verifier's own event log. -/
theorem tree_batch {n : Nat} (reg : Registry n)
    (t : Tree n) (ms : RootProof) (z : Checked GF192Word n)
    (rs : List Item) (decoder : Scaled384.Decoder)
    (ok : decideRoot reg t ms = some z)
    (aligned : t.leaves.map Leaf.inputs = rs.map (fun r => r.statement.words))
    (accepted : verify rs = true) :
    Headers rs ∧ z.front.acc.rbrNum = (4 * n + 1) * z.numSameVkMerges ∧
      ((KnownAt rs ∧ ∀ r ∈ rs, ∃ l ∈ t.leaves,
        l.inputs = r.statement.words ∧ l.Valid reg) ∨
       Charged decoder rs ∨ TreeEvent reg t ms z) := by
  obtain ⟨_,_,_,_,_,_,cost,_,leaves⟩ :=
    tree_sound reg t ms z ok
  obtain ⟨headers,knowledge⟩ := decoded_batch rs decoder accepted
  refine ⟨headers,cost,?_⟩
  rcases leaves with valid | bad
  · rcases knowledge with known | charge
    · refine .inl ⟨known,?_⟩
      intro r hr
      have mem : r.statement.words ∈ t.leaves.map Leaf.inputs := by
        rw [aligned]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      obtain ⟨l,hl,e⟩ := List.mem_map.mp mem
      exact ⟨l,hl,e,valid l hl⟩
    · exact .inr (.inl charge)
  · exact .inr (.inr bad)

end

/-! The batch uses one sampler. Coordinates may share randomness. The
reference root, pre-challenge log and strategy of each coordinate stay fixed.
A discrepancy between the actual byte law and the reference law is paid
by that coordinate's replay cost. -/

structure Column (X : Type) where
  statement : CircuitDynamicStatement
  bytes : X → ByteArray
  log : PreChallenge384
  root : Digest384
  strategy : CircuitStrategy384
  candidate : StageDecoder384

variable {X : Type}

@[expose] def draw (cs : List (Column X)) (x : X) : List Item :=
  cs.map fun c => ⟨c.statement,c.bytes x,c.log⟩

theorem bytes_pos (d : SampleDist X) (c : Column X) :
    0 < (d.vals.map c.bytes).length := by
  rw [List.length_map,SampleDist.vals,List.length_map,length_finRange_eq]
  exact d.cardPos

/-- The alphabet is a parameter to avoid ever constructing the full field
when running an audit. The bound below specializes it to the 192-bit field. -/
@[expose] def budget (d : SampleDist X) (k : Nat) (coins : List GF192Word)
    (pos : 0 < coins.length) : List (Column X) → ExactRat
  | [] => ExactRat.zero
  | c :: cs =>
    let loss := measuredProximity384 c.statement c.root c.log c.strategy coins pos c.candidate
    let cost := replayCost c.statement c.root c.strategy (d.vals.map c.bytes) (bytes_pos d c)
      coins pos k
    (((referenceBudget c.statement loss).mul (ExactRat.ofNat k)).add cost).add
      (budget d k coins pos cs)

private theorem union_le (d : SampleDist X) (p q : X → Bool) :
    (d.probOf fun x => p x || q x).le ((d.probOf p).add (d.probOf q)) := by
  have count (xs : List (Fin d.card)) :
      xs.countP (fun i => p (d.sample i) || q (d.sample i)) ≤
        xs.countP (fun i => p (d.sample i)) + xs.countP (fun i => q (d.sample i)) := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i xs ih =>
      rw [List.countP_cons,List.countP_cons,List.countP_cons,Nat.add_add_add_comm]
      exact Nat.add_le_add ih (by cases p (d.sample i) <;> cases q (d.sample i) <;> decide)
  unfold QProb.le ExactRat.le QProb.add ExactRat.add
  dsimp only [SampleDist.probOf]
  rw [← Nat.add_mul,Nat.mul_assoc]
  simp only [← List.countP_eq_length_filter]
  exact Nat.mul_le_mul_right _ (count _)

private theorem sample_mass (d : SampleDist X) (c : Column X) (f : ByteArray → Bool) :
    (d.probOf fun x => f (c.bytes x)) = empirical (d.vals.map c.bytes) (bytes_pos d c) f := by
  unfold SampleDist.probOf empirical
  congr 1
  · simp only [SampleDist.vals,List.filter_map,List.length_map,Function.comp_def]
  · rw [List.length_map,SampleDist.vals,List.length_map,length_finRange_eq]

attribute [local irreducible] fieldRange

/-- The wire bound uses the actual circuit's RbrKnowledgeGhost through
CircuitRbr.ghost and circuit_rbr_knowledge. Its algebraic charge per
coordinate is (4 * depth + 8) / 2^192 before transport and proximity. -/
theorem batch_failure_le (d : SampleDist X) (k : Nat) (cs : List (Column X)) :
    (d.probOf fun x => (draw cs x).any Item.lost).le (budget d k fieldCoins fieldCoins_pos cs) := by
  induction cs with
  | nil =>
    change ((finRange d.card).filter (fun _ => false)).length * 1 ≤ 0 * d.card
    have empty : (finRange d.card).filter (fun _ => false) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)
    rw [empty,List.length_nil,Nat.zero_mul,Nat.zero_mul]
    exact Nat.le_refl _
  | cons c cs ih =>
    simp only [draw,List.map_cons,List.any_cons,budget]
    refine ExactRat.le_trans (union_le d (fun x => wireFailure c.statement c.log (c.bytes x))
      (fun x => (draw cs x).any Item.lost)) (QProb.add_le_add ?_ ih)
    rw [sample_mass d c (wireFailure c.statement c.log)]
    exact measured_wire_bound384 _ _ _ _ _ _ (bytes_pos d c) k

/-- Acceptance above the error share forces an actual sampled accepting
batch with a satisfying tuple. Strict excess is a separate condition on
the population, and cannot be inferred from one accepted byte string. -/
theorem accepted_above_error (d : SampleDist X) (k : Nat) (cs : List (Column X))
    (excess : (budget d k fieldCoins fieldCoins_pos cs).lt
      (d.probOf fun x => verify (draw cs x))) :
    ∃ i : Fin d.card, verify (draw cs (d.sample i)) = true ∧
      Headers (draw cs (d.sample i)) ∧ KnownAt (draw cs (d.sample i)) := by
  let good := fun i : Fin d.card =>
    verify (draw cs (d.sample i)) && !(draw cs (d.sample i)).any Item.lost
  cases h : (finRange d.card).any good with
  | true =>
    obtain ⟨i,_,ok⟩ := List.any_eq_true.mp h
    obtain ⟨pass,clean⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨i,pass,headers_of_verify _ pass,known_of_clean _ pass ((Bool.not_eq_true' _).mp clean)⟩
  | false =>
    have inc : (d.probOf fun x => verify (draw cs x)).le
        (d.probOf fun x => (draw cs x).any Item.lost) := by
      unfold QProb.le ExactRat.le
      dsimp only [SampleDist.probOf]
      apply Nat.mul_le_mul_right
      rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
      apply List.countP_mono_left
      intro i hi pass
      cases bad : (draw cs (d.sample i)).any Item.lost with
      | true => rfl
      | false =>
        have live : (finRange d.card).any good = true :=
          List.any_eq_true.mpr ⟨i,hi,Bool.and_eq_true_iff.mpr ⟨pass,congrArg Bool.not bad⟩⟩
        exact False.elim (Bool.false_ne_true (h.symm.trans live))
    exact False.elim (Nat.not_lt_of_ge (ExactRat.le_trans inc (batch_failure_le d k cs)) excess)

/-- Both the sender and the fixture record the salt and the two columns. -/
@[expose] def recorded (s : CircuitDynamicStatement) (w : CircuitDynamicWitness) :=
  PreChallenge384.ofOracle (Scaled384.commitSalted s.depth 2 (witnessSalts w 0)
    [(witnessBank s w).read, (maskBank s w).read])

private theorem issued (s : CircuitDynamicStatement) (w : CircuitDynamicWitness)
    (valid : ValidCircuitWitness s w = true) :
    ∃ raw, let r : Item := ⟨s,raw,recorded s w⟩
           r.check = true ∧ (r.lost = false ∨ r.log.Alias) := by
  obtain ⟨p,_,root,_,rd,ok⟩ := circuit_wire_complete s w valid
  refine ⟨encodeCircuit384 s p,ok,?_⟩
  rcases extractCircuitWitness384_honest s w valid with ⟨v,hv,_,good⟩ | alias
  · left
    change wireFailure s (recorded s w) (encodeCircuit384 s p) = false
    simp only [wireFailure,rd,root,recorded,hv,Option.map_some,Option.getD_some,good,Bool.not_true,
      Bool.and_false]
  · exact .inr alias

/-- Distinct public products and sums, each with two private wires and the
shipped query budget. The only fallback for honest logs is a pair of
different inputs in one of those same finite logs. -/
theorem two_item_witness :
    let s := factorStatement gf192One gf192Zero ⟨1,2,3,4⟩
    let t := factorStatement gf192Zero gf192One ⟨1,2,3,4⟩
    let u : CircuitDynamicWitness := ⟨#[gf192One,gf192One],default⟩
    let v : CircuitDynamicWitness := ⟨#[gf192Zero,gf192One],⟨7,8,9,10,11,12⟩⟩
    ∃ a b : ByteArray, let rs : List Item := [⟨s,a,recorded s u⟩,⟨t,b,recorded t v⟩]
                     verify rs = true ∧ Headers rs ∧
                       (KnownAt rs ∨ (recorded s u).Alias ∨ (recorded t v).Alias) := by
  intro s t u v
  have hu : ValidCircuitWitness s u = true := (factorStatement_valid _ _ _ _ _).mpr
    ⟨gf192RingModel.mul_one _,gf192RingModel.add_left_neg _⟩
  have hv : ValidCircuitWitness t v = true := (factorStatement_valid _ _ _ _ _).mpr
    ⟨gf192RingModel.zero_mul _,gf192RingModel.zero_add _⟩
  obtain ⟨a,ha,ea⟩ := issued s u hu
  obtain ⟨b,hb,eb⟩ := issued t v hv
  refine ⟨a,b,?_⟩
  intro rs
  have pass : verify rs = true := by
    simp only [verify,rs,List.all_cons,List.all_nil,ha,hb,Bool.true_and]
  refine ⟨pass,headers_of_verify rs pass,?_⟩
  rcases ea with ca | bad
  · rcases eb with cb | bad
    · exact .inl (known_of_clean rs pass (by
        simp only [rs,List.any_cons,List.any_nil,ca,cb,Bool.false_or]))
    · exact .inr (.inr bad)
  · exact .inr (.inl bad)

/-- Small-query executable check of extraction, an erased log, and a
malformed second item. The kernel witness above uses the shipped profile. -/
@[expose] def audit : Bool := Id.run do
  let s := { factorStatement gf192One gf192Zero ⟨1,2,3,4⟩ with logQueries := testLogQueries }
  let w : CircuitDynamicWitness := ⟨#[gf192One,gf192One],default⟩
  let some raw := proveCircuitBytes384 s w | return false
  let r : Item := ⟨s,raw,recorded s w⟩
  let some v := r.extract | return false
  let erased := {r with log := default}
  let malformed := {r with raw := raw.push 0}
  return verify [r,erased] && ValidCircuitWitness s v && !r.lost && erased.lost &&
    !(verify [r,malformed])


section
open Aurora.Proof.ArbitraryVkTreePcd Aurora.Proof.VirtualSpartanMosaic
open Aurora.Exec.KeccakDuplexMerkle (keccakLeafHash256)

/-- The six-word public header is followed by the limbs of the first
public input. The circuit verifier checks the full statement independently.
The Mosaic proof binds the whole word list and prices the debit by that input. -/
@[expose] def pricePorts (p : LeafPorts) : LeafPorts :=
  {p with inputs := (p.inputs.drop 6).take 3}

@[expose] def priceSpec : SemanticSpec where
  semVk := keccakLeafHash256 #[0x4641435450524943,6,3,0,100,8,1]
  A := pocketSpec.A
  floor := pocketSpec.floor
  before p := pocketSpec.before (pricePorts p)
  after p := pocketSpec.after (pricePorts p)
  Step p v := pocketSpec.Step (pricePorts p) v
  step_run p v := pocketSpec.step_run (pricePorts p) v
  PortMap := Nat
  checkPorts addr p s := decide (PocketStep addr (pricePorts p) s.value)

@[expose] def priceGear {n : Nat} (k : RouterKey n) : GearRefinement priceSpec k where
  portMap := (0 : Nat)
  refines p s _ _ _ hp he := by
    rw [he]
    change PocketStep 0 (pricePorts p) s.value
    exact of_decide_eq_true (show decide (PocketStep 0 (pricePorts p) s.value) = true from hp)

/-- A circuit receipt and an accepted Mosaic receipt agree on the
serialized statement, including the output whose value fixes the debit. -/
theorem tree_batch_witness :
    ∃ (a : Item) (t : Tree 0) (z : Checked GF192Word 0),
      let reg := scalarRegistry priceSpec (priceGear scalarRouter)
      verify [a] = true ∧ t.leaves.map Leaf.inputs = [a.statement.words] ∧
      decideRoot reg t (proveTree reg t) = some z ∧
      z.front.acc.ramBoundary = [⟨0,100,98⟩] ∧ ∀ l ∈ t.leaves, l.Valid reg := by
  let s := factorStatement gf192One gf192Zero ⟨1,2,3,4⟩
  let w : CircuitDynamicWitness := ⟨#[gf192One,gf192One],default⟩
  obtain ⟨raw,pass,_⟩ := issued s w ((factorStatement_valid _ _ _ _ _).mpr
    ⟨gf192RingModel.mul_one _,gf192RingModel.add_left_neg _⟩)
  let p : LeafPorts := ⟨priceSpec.semVk,s.words,[⟨0,100,98⟩]⟩
  have check : (priceGear scalarRouter).check p scalarStatement = true := by
    refine ((priceGear scalarRouter).check_iff _ _).mpr ⟨rfl,?_⟩
    change decide (PocketStep 0 (pricePorts p) gf192One) = true
    exact decide_eq_true (show PocketStep 0 (pricePorts p) gf192One from
      ⟨rfl,rfl,Nat.le_refl _,rfl⟩)
  obtain ⟨valid,z,ok,_,ram,_⟩ := scalar_accepts _ _ _ check rfl
  refine ⟨⟨s,raw,recorded s w⟩,.leaf (scalarLeaf p),z,?_,rfl,ok,ram,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨pass,rfl⟩
  · intro l mem
    obtain rfl := List.mem_singleton.mp mem
    exact valid

end
end Batch

namespace Evm

open Aurora.Mounts.JauneEvmMount Aurora.Mounts.JauneEvmMount.SkewBlockCfg

/-- The two deployments at one address and the code of an empty account.
The two occurrences may coincide, in which case they do not constitute a clash. -/
@[expose] def CodeCollision (a b : ByteArray) : Prop :=
  ∃ x ∈ [a,b,ByteArray.empty], ∃ y ∈ [a,b,ByteArray.empty],
    x ≠ y ∧ evmKeccakBytes x = evmKeccakBytes y

abbrev CodesApart (a b : ByteArray) := ¬ CodeCollision a b

/-- Hash each entry once, retaining the input alongside its digest. -/
@[expose] def codeClash (a b : ByteArray) : Bool :=
  let table := [a,b,ByteArray.empty].map fun x => (x, evmKeccakBytes x)
  table.any fun x => table.any fun y => decide (x.1 ≠ y.1 ∧ x.2 = y.2)

theorem codeClash_iff (a b : ByteArray) : codeClash a b = true ↔ CodeCollision a b := by
  simp only [codeClash, CodeCollision, List.any_map, Function.comp_def, List.any_eq_true,
    decide_eq_true_eq]

/-- The finite check covers both comparisons with empty code as well as
the comparison across states. Equal bytes need no hash assumption. -/
theorem codesApart_or_collision (a b : ByteArray) :
    (codeClash a b = false ∧ CodesApart a b ∧
      (a ≠ b → evmKeccakBytes a ≠ evmKeccakBytes b)) ∨
    (codeClash a b = true ∧ CodeCollision a b) := by
  cases h : codeClash a b with
  | true => exact .inr ⟨rfl, (codeClash_iff a b).mp h⟩
  | false =>
    have clean : CodesApart a b := by
      intro bad
      have e := (codeClash_iff a b).mpr bad
      rw [h] at e
      contradiction
    exact .inl ⟨rfl, clean, fun ne eq => clean
      ⟨a, .head _, b, .tail _ (.head _), ne, eq⟩⟩

theorem codesApart_witness :
    let a : ByteArray := ⟨#[0x61, 0x62, 0x63]⟩
    let b : ByteArray := ⟨((List.range 135).map UInt8.ofNat).toArray⟩
    CodesApart a b ∧ evmKeccakBytes a ≠ evmKeccakBytes b := by
  intro a b
  have ha : evmKeccakBytes a =
      0x4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45#256 :=
    evmKeccakBytes_abc_kat
  have hb : evmKeccakBytes b =
      0xcbdfd9dee5faad3818d6b06f95a219fd290b0e1706f6a82e5a595b9ce9faca62#256 :=
    evmKeccakBytes_kat135
  constructor
  · rintro ⟨x,hx,y,hy,ne,eq⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact ne rfl
      | (simp only [ha, hb, evmKeccakBytes_empty_kat] at eq
         revert eq
         decide)
  · rw [ha, hb]
    decide

/-- Persistent fields at a mounted frame boundary. Transient storage and
the refund counter belong to the execution result, outside this map. -/
structure Account where
  code : ByteArray
  nonce : UInt64
  balance : EvmWord
  storage : EvmWord → EvmWord

abbrev Accounts := BitVec 160 → Account

/-- Only a completed frame publishes a store. On REVERT or an exceptional
exit the mounted interpreter itself supplies the entry snapshot. -/
@[expose] def publishStore (s : Accounts) (acct : BitVec 160) (r : Result) : Accounts :=
  match r.1 with
  | .halted t _ => fun i => if i = acct then { s i with storage := t.world.storage } else s i
  | _ => s

@[expose] def runAccount (s : Accounts) (acct : BitVec 160) (data : List UInt8)
    (gas fuel : Nat) (rs : List (EvmSkewRegion (s acct).code.data.toList)) : Result :=
  evmSkewTrace ⟨startFrame (s acct).code.data.toList data gas (s acct).storage (fun _ => 0),
    0, 0⟩ fuel rs

/-- Arbitrary deployed bytecode, calldata, gas, fuel and checked schedule.
The target gets precisely the reference frame's store. A nonzero exit
restores the entire account map and the initial refund. -/
theorem singleFrame (s : Accounts) (acct : BitVec 160) (data : List UInt8)
    (gas fuel : Nat) (rs : List (EvmSkewRegion (s acct).code.data.toList)) :
    let r := runAccount s acct data gas fuel rs
    let post := publishStore s acct r
    r.1 = runCancunFuel fuel
      (startFrame (s acct).code.data.toList data gas (s acct).storage (fun _ => 0)) ∧
    (∀ other, other ≠ acct → (post other).code = (s other).code ∧
      (post other).nonce = (s other).nonce ∧ (post other).balance = (s other).balance ∧
      (post other).storage = (s other).storage) ∧
    ∀ t k, r.1 = .halted t k → (post acct).storage = t.world.storage ∧
      (k ≠ 0 → post = s ∧ r.2 = 0) := by
  intro r post
  refine ⟨evmSkewTrace_project ⟨startFrame (s acct).code.data.toList data gas
    (s acct).storage (fun _ => 0), 0, 0⟩ fuel rs, ?_, ?_⟩
  · intro other ne
    have same : post other = s other := by
      unfold post publishStore
      cases r.1 <;> first | rfl | exact ite_eq_right ne
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro t k h
    constructor
    · simp only [post, publishStore, h, ↓reduceIte]
    · intro failed
      obtain ⟨⟨restored,_,_⟩,refund⟩ := evmSkewTrace_failed
        (s acct).code.data.toList data gas fuel (s acct).storage (fun _ => 0) 0 rs t k failed h
      refine ⟨?_, refund⟩
      funext i
      simp only [post, publishStore, h, restored]
      split
      · rename_i eq
        subst i
        rfl
      · rfl

/-- SSTORE 1 at slot zero, followed by STOP or REVERT. Address 2 has
nonempty code and different contents at the same storage key. -/
@[expose] def frameFixture (rev : Bool) : Accounts := fun i =>
  if i = 1 then
    ⟨if rev then ⟨#[0x60,1,0x5f,0x55,0x5f,0x5f,0xfd]⟩ else ⟨#[0x60,1,0x5f,0x55,0]⟩,
      1, 0, fun _ => 0⟩
  else if i = 2 then ⟨⟨#[0x5b,0]⟩, 7, 42, storageSet (fun _ => 0) 0 9⟩
  else ⟨ByteArray.empty, 0, 0, fun _ => 0⟩

@[expose] def frameCheck (rev : Bool) : Bool :=
  let s := frameFixture rev
  let r := runAccount s 1 [] 30000 6 [.straight (line (s 1).code.data.toList 0 3)]
  let post := publishStore s 1 r
  match r.1 with
  | .halted _ k =>
    k == (if rev then 1 else 0) && (post 1).storage 0 == (if rev then 0 else 1) &&
    (post 2).code == (s 2).code && (post 2).nonce == 7 &&
    (post 2).balance == 42 && (post 2).storage 0 == 9
  | _ => false

set_option maxRecDepth 8192 in
theorem singleFrame_witness : frameCheck false = true ∧ frameCheck true = true := ⟨rfl,rfl⟩

@[expose] def audit : Bool :=
  frameCheck false && frameCheck true &&
  !codeClash (frameFixture false 1).code (frameFixture true 1).code

end Evm

/-! ## System and SPL balance effects on mounted account buffers

Each input region represents one distinct aligned account record. Authorization,
mint checks and account resolution precede these effects. This models the
fee-free balance updates, independently of the code which requests them. -/
namespace Svm
open Aurora.Mounts.SvmMount Aurora.Target.ChainPackage

inductive Asset where
  | lamports | spl

/-- The aligned loader header ends at byte 88. The SPL amount follows the
mint and authority keys in the account data. -/
@[expose] def Asset.offset : Asset → Nat
  | .lamports => 72
  | .spl => 88 + 64

@[expose] def row (m : SvmMemory) (i : Nat) : ByteArray := m.bytes (.input i)

@[expose] def balance (k : Asset) (m : SvmMemory) (i : Nat) : Nat :=
  (m.load ⟨.input i, k.offset⟩ 8).toNat

@[expose] def dataLen (m : SvmMemory) (i : Nat) : Nat :=
  (m.load ⟨.input i, 80⟩ 8).toNat

@[expose] def fits (k : Asset) (m : SvmMemory) (i : Nat) : Bool :=
  decide (88 ≤ (row m i).size ∧ k.offset + 8 ≤ (row m i).size) &&
    decide (88 + dataLen m i ≤ (row m i).size ∧
      (match k with | .lamports => 0 | .spl => 165) ≤ dataLen m i)

@[expose] def writable (m : SvmMemory) (i : Nat) : Bool :=
  (m.inputs[i]?.map InputRegion.writable).getD false

@[expose] def put (k : Asset) (m : SvmMemory) (i v : Nat) : SvmMemory :=
  m.store ⟨.input i, k.offset⟩ 8 (UInt64.ofNat v)

@[expose] def sourceAllowed (k : Asset) (m : SvmMemory) (src : Nat) : Bool :=
  match k with
  | .lamports => decide (dataLen m src = 0)
  | .spl => true

/-- No aliasing, resize, overdraft or wrapping credit. The System source
has empty account data. Both operands are read before either store. -/
@[expose] def transfer (k : Asset) (m : SvmMemory) (src dst amount : Nat) : Option SvmMemory :=
  if src ≠ dst ∧ writable m src = true ∧ writable m dst = true ∧
      fits k m src = true ∧ fits k m dst = true ∧
      sourceAllowed k m src = true ∧
      amount ≤ balance k m src ∧ balance k m dst + amount < 2^64 then
    some (put k (put k m src (balance k m src - amount)) dst (balance k m dst + amount))
  else none

/-- A read supplies no destination. A write supplies a destination and
amount, and replies with the remaining source balance. -/
@[expose] def invoke (k : Asset) (src : Nat) (payment : Option (Nat × Nat))
    (m : SvmMemory) : Option (Nat × SvmMemory) :=
  match payment with
  | none => if fits k m src then some (balance k m src, m) else none
  | some (dst, amount) => (transfer k m src dst amount).map fun t => (balance k t src, t)

theorem steady (k : Asset) (src : Nat) (payment : Option (Nat × Nat))
    (m t u : SvmMemory) (x y : Nat)
    (first : invoke k src payment m = some (x,t))
    (second : invoke k src payment m = some (y,u)) : x = y ∧ t = u :=
  Prod.mk.inj (Option.some.inj (first.symm.trans second))

theorem read_replay (k : Asset) (src : Nat) (m t : SvmMemory) (x : Nat)
    (ok : invoke k src none m = some (x,t)) :
    t = m ∧ x = balance k m src ∧ invoke k src none t = some (x,t) := by
  cases pass : fits k m src with
  | false =>
    simp only [invoke, pass, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at ok
  | true =>
    have first : invoke k src none m = some (balance k m src, m) := by
      simp only [invoke, pass, ↓reduceIte]
    have both := steady k src none m t m x (balance k m src) ok first
    exact ⟨both.2, both.1, (congrArg (invoke k src none) both.2).trans ok⟩

private theorem row_other (k : Asset) (m : SvmMemory) (i j v : Nat) (ne : i ≠ j) :
    row (put k m i v) j = row m j := by
  simp only [row, put, SvmMemory.store, SvmMemory.setBytes, SvmMemory.bytes,
    Array.getElem?_modify, ite_eq_right ne]

private theorem row_same (k : Asset) (m : SvmMemory) (i v : Nat)
    (room : k.offset + 8 ≤ (row m i).size) :
    row (put k m i v) i = storeLE64 (row m i) k.offset (UInt64.ofNat v) 8 := by
  cases h : m.inputs[i]? with
  | none =>
    simp only [row, SvmMemory.bytes, h, Option.map_none, Option.getD_none] at room
    change k.offset + 8 ≤ 0 at room
    omega
  | some r =>
    simp only [row, put, SvmMemory.store, SvmMemory.setBytes, SvmMemory.bytes,
      Array.getElem?_modify, ↓reduceIte, h, Option.map_some, Option.getD_some]

private theorem readback (k : Asset) (m t : SvmMemory) (i v : Nat)
    (room : k.offset + 8 ≤ (row m i).size) (small : v < 2^64)
    (written : row t i = storeLE64 (row m i) k.offset (UInt64.ofNat v) 8) :
    balance k t i = v := by
  change (loadLE64 (row t i) k.offset 8).toNat = v
  rw [written, loadLE64_storeLE64_same _ _ _ room, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]

/-- The full 32-byte program owner, the encoded data length and the actual
region size are preserved. All bytes outside the balance word are framed. -/
@[expose] def AccountFrame (k : Asset) (a b : ByteArray) : Prop :=
  b.extract 40 72 = a.extract 40 72 ∧ loadLE64 b 80 8 = loadLE64 a 80 8 ∧ b.size = a.size ∧
  ∀ j, j < a.size → j < k.offset ∨ k.offset + 8 ≤ j → b.get! j = a.get! j

private theorem frame_store (k : Asset) (a : ByteArray) (v : UInt64) (room : 88 ≤ a.size) :
    AccountFrame k a (storeLE64 a k.offset v 8) := by
  have off : 72 ≤ k.offset := by cases k <;> decide
  refine ⟨?_, loadLE64_storeLE64_other _ _ _ _ (by cases k <;> decide),
    size_storeLE64 _ _ _ _, fun j _ hj => get_storeLE_other a k.offset v.toNat 8 j hj⟩
  apply (words_iff_bytes (storeLE64 a k.offset v 8) a 40 40 4
    (by rw [size_storeLE64]; omega) (by omega)).mp
  intro i hi
  exact loadLE64_storeLE64_other _ _ _ _ (.inr (by omega))

/-- Exact debit and credit in natural numbers, conservation across the
two participants and identity on every other record. -/
theorem transfer_tokens (k : Asset) (m t : SvmMemory) (src dst amount : Nat)
    (ok : transfer k m src dst amount = some t) :
    balance k t src + amount = balance k m src ∧
    balance k t dst = balance k m dst + amount ∧
    balance k t src + balance k t dst = balance k m src + balance k m dst ∧
    (∀ i, AccountFrame k (row m i) (row t i)) ∧
    ∀ i, src ≠ i → dst ≠ i → row t i = row m i := by
  unfold transfer at ok
  split at ok
  · rename_i pass
    obtain ⟨ne, _, _, fs, fd, _, funds, limit⟩ := pass
    simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at fs fd
    let x := balance k m src - amount
    let y := balance k m dst + amount
    let u := put k m src x
    let out := put k u dst y
    have ht : t = out := (Option.some.inj ok).symm
    rw [ht]
    have s : row out src = storeLE64 (row m src) k.offset (UInt64.ofNat x) 8 :=
      (row_other k u dst src y (Ne.symm ne)).trans (row_same k m src x fs.1.2)
    have keep : row u dst = row m dst := row_other k m src dst x ne
    have d : row out dst = storeLE64 (row m dst) k.offset (UInt64.ofNat y) 8 := by
      have h := row_same k u dst y (by rw [keep]; exact fd.1.2)
      rw [keep] at h
      exact h
    have rest : ∀ i, src ≠ i → dst ≠ i → row out i = row m i := fun i hs hd =>
      (row_other k u dst i y hd).trans (row_other k m src i x hs)
    have bound : balance k m src < 2^64 := (m.load ⟨.input src, k.offset⟩ 8).toNat_lt
    have debit := readback k m out src x fs.1.2
      (Nat.lt_of_le_of_lt (Nat.sub_le (balance k m src) amount) bound) s
    have credit := readback k m out dst y fd.1.2 limit d
    have debited : balance k out src + amount = balance k m src := by
      rw [debit]
      exact Nat.sub_add_cancel funds
    refine ⟨debited, credit, ?_, ?_, rest⟩
    · rw [credit]
      unfold y
      rw [Nat.add_comm (balance k m dst), ← Nat.add_assoc, debited]
    · intro i
      by_cases hs : src = i
      · subst i
        rw [s]
        exact frame_store _ _ _ fs.1.1
      by_cases hd : dst = i
      · subst i
        rw [d]
        exact frame_store _ _ _ fd.1.1
      rw [rest i hs hd]
      exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
  · contradiction

@[expose] def sampleRegion (i : Nat) (write : Bool) (sol : UInt64)
    (tokens : Option UInt64) : InputRegion :=
  let len := if tokens.isSome then 165 else 0
  let b := storeLE64 (zeroBytes (88 + len)) 40 (if tokens.isSome then 17 else 0) 8
  let b := storeLE64 (storeLE64 b 72 sol 8) 80 (UInt64.ofNat len) 8
  let data := match tokens with
    | none => b
    | some v => storeLE64 b 152 v 8
  { vaddrOffset := 256*i, data, addressSpaceReserved := 256, writable := write }

@[expose] def sampleMem : SvmMemory :=
  { SvmMemory.empty with inputs := #[
    sampleRegion 0 true 19 none, sampleRegion 1 true 3 (some 20),
    sampleRegion 2 true 0xffffffffffffffff (some 4), sampleRegion 3 false 13 (some 6)] }

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Both nonzero transfers produce actual mounted memories. The bystander
is a read-only token account with a distinct balance. -/
theorem transfer_witness :
    ∃ t u, transfer .lamports sampleMem 0 1 7 = some t ∧
      transfer .spl sampleMem 1 2 5 = some u ∧
      invoke .spl 3 none sampleMem = some (6,sampleMem) ∧
      (∀ i, AccountFrame .lamports (row sampleMem i) (row t i)) ∧
      (∀ i, AccountFrame .spl (row sampleMem i) (row u i)) := by
  have h : (transfer .lamports sampleMem 0 1 7).isSome = true ∧
      (transfer .spl sampleMem 1 2 5).isSome = true := by decide +kernel
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h.2
  exact ⟨t, u, ht, hu, rfl, (transfer_tokens _ _ _ _ _ _ ht).2.2.2.1,
    (transfer_tokens _ _ _ _ _ _ hu).2.2.2.1⟩

/-- Exercise consecutive updates, a repeated read and rejected requests. -/
@[expose] def audit : Bool :=
  let m := sampleMem
  match invoke .lamports 0 (some (1,7)) m with
  | none => false
  | some (a,t) =>
    match invoke .spl 1 (some (2,5)) t with
    | none => false
    | some (b,u) =>
      a == 12 && b == 15 && balance .lamports u 1 == 10 && balance .spl u 2 == 9 &&
      (invoke .spl 3 none u).map Prod.fst == some 6 &&
      (invoke .spl 3 none u >>= fun p => invoke .spl 3 none p.2).map Prod.fst == some 6 &&
      row m 3 == row u 3 &&
      ([0,1,2,3].all fun i => (row m i).extract 40 72 == (row u i).extract 40 72 &&
        dataLen m i == dataLen u i && (row m i).size == (row u i).size) &&
      (transfer .lamports m 0 2 1).isNone && (transfer .spl m 1 2 21).isNone &&
      (transfer .spl m 1 3 1).isNone && (transfer .spl m 1 1 5).isNone

end Svm

end Aurora.Target.WorkshopProofPatterns
end
