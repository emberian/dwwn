module
/-
Copyright (c) 2026. Released under the GNU Affero General Public License v3.0.
-/
public import Aurora.Proof.ArbitraryVkTreePcd
import all Aurora.Proof.ArbitraryVkTreePcd
import all Aurora.Proof.VirtualSpartanMosaic

/-!
# Counting the merge challenges of the tree receiver

The join frame commits to the two children. It does not serialize the node
path. Two copies of the same subtree can therefore ask the same question.
We keep occurrences and keys separate. The counting experiment charges a
fresh field answer once even if several occurrences read it.

The deterministic statements below concern actual duplex inputs. The finite
probability calculation is for a classical random oracle, with independent
uniform replies on the first use of each key. It is not a claim of uniformity
for a fixed permutation or a bound against quantum queries.
-/

set_option autoImplicit false
public section
namespace Aurora.Proof.ArbitraryVkTreePcd
open Aurora.Prelude Aurora.Exec Aurora.Proof.MosaicHolography
open Aurora.Proof.PresSquares Aurora.Proof.JaggedRound
open Aurora.Exec.FieldsSoA (GF192Word gf192RingModel)
open Aurora.Exec.Circuit384 (gf192_cancel)
open Aurora.Proof.VirtualSpartanMosaic
open Aurora.Exec.JaggedOpening (natWords nextRound replay replay_at)

local notation "E" => GF192Word
local notation "D" => gf192RingModel
variable {nu : Nat}

namespace MergeRom

/-- A full invocation, including the six-word predecessor. -/
structure Input where
  seed : Digest384
  tag : UInt64
  payload : List UInt64
  deriving DecidableEq

@[expose] def Input.digest (i : Input) := CircuitFS.step i.seed i.tag i.payload

@[expose] def Collision (log : List Input) : Prop :=
  ∃ i ∈ log, ∃ j ∈ log, i ≠ j ∧ i.digest = j.digest

private theorem recover {log : List Input} (clean : ¬ Collision log)
    {i j : Input} (a : i ∈ log) (b : j ∈ log) (eq : i.digest = j.digest) : i = j :=
  Classical.byContradiction fun ne => clean ⟨i,a,j,b,ne,eq⟩

/-- The exact pair of frames, including both arities and widths. -/
structure Origin where
  width : Nat
  left : List UInt64
  right : List UInt64
  deriving DecidableEq

@[expose] def origin (a b : Nat) (x y : Frontier E nu) : Origin :=
  ⟨nu,frontierFrame a x,frontierFrame b y⟩

@[expose] def child (ws : List UInt64) : Input := ⟨default,0x5452454550434430,ws⟩

@[expose] def Origin.join (o : Origin) : Input :=
  ⟨(child o.left).digest,0x545245454a4f494e,
   CircuitFS.words (child o.right).digest ++ natWords o.width⟩

@[expose] def Origin.log (o : Origin) := [o.join,child o.left,child o.right]

private theorem Origin.inj {log : List Input} (clean : ¬ Collision log)
    (o u : Origin) (a : o.log ⊆ log) (b : u.log ⊆ log)
    (eq : o.join.digest = u.join.digest) : o = u := by
  have h := recover clean (a (.head _)) (b (.head _)) eq
  obtain ⟨hl,_,hr⟩ := Input.mk.inj h
  obtain ⟨hr,hw⟩ := RootStatement.rootWords_append_inj _ _ _ _ hr
  have left := recover clean (a (.tail _ (.head _))) (b (.tail _ (.head _))) hl
  have right := recover clean (a (.tail _ (.tail _ (.head _))))
    (b (.tail _ (.tail _ (.head _)))) hr
  cases o
  cases u
  exact congr (congr (congrArg Origin.mk (JaggedOpening.natWords_injective hw))
    (congrArg Input.payload left)) (congrArg Input.payload right)

end MergeRom
open MergeRom

/-- Injectivity concerns the public projection, since unused accumulator
fields are not part of the frontier frame. -/
theorem joinSeedFS384_injective {m : Nat} (a b c d : Nat)
    (x y : Frontier E nu) (u v : Frontier E m)
    (clean : ¬ Collision ((origin a b x y).log ++ (origin c d u v).log))
    (same : joinSeedFS384 nu a b x y = joinSeedFS384 m c d u v) :
    SameFrontier a c x u ∧ SameFrontier b d y v := by
  have h := Origin.inj clean (origin a b x y) (origin c d u v)
    (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_right _ h) same
  exact ⟨frontierFrame_injective _ _ _ _ (congrArg Origin.left h),
    frontierFrame_injective _ _ _ _ (congrArg Origin.right h)⟩

namespace MergeRom

/-- The four possible transitions after the join. -/
inductive Frame where
  | pass (ws : List UInt64)
  | rho (ws : List UInt64)
  | round (ws : List UInt64)
  | close (ws : List UInt64)

@[expose] def Frame.input (s : Digest384) : Frame → Input
  | .pass ws => ⟨s,0x5452454550415353,ws⟩
  | .rho ws => ⟨s,0x5452454552484f31,ws⟩
  | .round ws => ⟨s,0x4a414752,ws⟩
  | .close ws => ⟨s,0x5452454547414d31,ws⟩

private theorem Frame.inj {s t : Digest384} {f g : Frame}
    (h : Frame.input s f = Frame.input t g) : s = t ∧ f = g := by
  cases f <;> cases g <;> simp [Frame.input] at h ⊢ <;> exact h

private theorem Frame.ne_join (o : Origin) (s : Digest384) (f : Frame) :
    o.join ≠ Frame.input s f := by
  cases f <;> simp [Origin.join,Frame.input]

inductive History where
  | start (o : Origin)
  | push (prev : History) (frame : Frame)

@[expose] def History.digest : History → Digest384
  | .start o => o.join.digest
  | .push p f => (Frame.input p.digest f).digest

@[expose] def History.log : History → List Input
  | .start o => o.log
  | .push p f => Frame.input p.digest f :: p.log

@[expose] def History.origin : History → Origin
  | .start o => o
  | .push p _ => p.origin

/-- Count a job on a pass or on absorbing a completed fold. -/
@[expose] def History.index : History → Nat
  | .start _ => 0
  | .push p (.pass _) | .push p (.close _) => p.index + 1
  | .push p (.rho _) | .push p (.round _) => p.index

private theorem History.inj {log : List Input} (clean : ¬ Collision log)
    (p q : History) (a : p.log ⊆ log) (b : q.log ⊆ log)
    (eq : p.digest = q.digest) : p = q := by
  induction p generalizing q with
  | start o =>
    cases q with
    | start u => exact congrArg History.start (Origin.inj clean o u a b eq)
    | push q g => exact False.elim (Frame.ne_join o q.digest g
        (recover clean (a (.head _)) (b (.head _)) eq))
  | push p f ih =>
    cases q with
    | start u => exact False.elim (Frame.ne_join u p.digest f
        (recover clean (b (.head _)) (a (.head _)) eq.symm))
    | push q g =>
      obtain ⟨e,rfl⟩ := Frame.inj (s := p.digest) (t := q.digest) (f := f) (g := g)
        (recover clean (a (.head _)) (b (.head _)) eq)
      rw [ih q (fun _ h => a (.tail _ h)) (fun _ h => b (.tail _ h)) e]

@[expose] def History.combine (p : History) (a b : Claim E nu) :=
  p.push (.rho (holoClaimWords a ++ holoClaimWords b))

@[expose] def History.round (p : History) (m : E × E) :=
  p.push (.round (Scaled.limbs m.1 ++ Scaled.limbs m.2))

/-- Most recent message first, with no message at the combiner. -/
@[expose] def History.rounds (p : History) : List (E × E) → History
  | [] => p
  | m :: ms => (p.rounds ms).round m

theorem History.rounds_digest (p : History) (ms : List (E × E)) :
    (p.rounds ms).digest = ms.reverse.foldl nextRound p.digest := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,← ih]
    rfl

theorem History.rounds_position (p : History) (ms : List (E × E)) :
    (p.rounds ms).index = p.index ∧ (p.rounds ms).origin = p.origin := by
  induction ms with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih => exact ih

structure Query (nu : Nat) where
  prior : History
  a : Claim E nu
  b : Claim E nu
  rev : List (E × E)

@[expose] def Query.chain (q : Query nu) := (q.prior.combine q.a q.b).rounds q.rev

/-- The actual last input of a challenge query, before sampling. -/
@[expose] def Query.input (q : Query nu) : Input :=
  match q.chain with
  | .start o => o.join
  | .push p f => Frame.input p.digest f

theorem Query.input_digest (q : Query nu) : q.input.digest = q.chain.digest := by
  unfold Query.input
  cases q.chain <;> rfl

private theorem Query.inj {x y : Query nu} (h : x.chain = y.chain) : x = y := by
  obtain ⟨p,a,b,ms⟩ := x
  obtain ⟨q,c,d,ns⟩ := y
  induction ms generalizing ns with
  | nil =>
    cases ns with
    | nil =>
      obtain ⟨rfl,hw⟩ := History.push.inj h
      obtain ⟨rfl,hb⟩ := holoClaimWords_append_inj a c _ _ (Frame.rho.inj hw)
      have he := (holoClaimWords_append_inj b d [] [] (by simpa using hb)).1
      rw [he]
    | cons => cases (History.push.inj h).2
  | cons m ms ih =>
    cases ns with
    | nil => cases (History.push.inj h).2
    | cons n ns =>
      obtain ⟨h',hw⟩ := History.push.inj h
      obtain ⟨ha,hb⟩ := RootStatement.limbs_append_inj m.1 n.1 _ _ (Frame.round.inj hw)
      have he := (RootStatement.limbs_append_inj m.2 n.2 [] [] (by simpa using hb)).1
      have hm := Prod.ext ha he
      subst m
      exact congrArg (fun t : Query nu => { t with rev := n :: t.rev }) (ih ns h')

/-- Addressed occurrence in a replay. Neither the accumulated terminal
value nor the node path contributes to this job's challenges. -/
structure Site (nu : Nat) where
  prior : History
  event : Merge E nu

@[expose] def Site.query (s : Site nu) (i : Nat) : Query nu :=
  ⟨s.prior,s.event.left,s.event.right,((s.event.tr.take i).map Prod.fst).reverse⟩

@[expose] def Site.Valid (s : Site nu) : Prop :=
  FsMergeCausal s.prior.digest s.event ∧ s.event.tr.length = nu + nu

@[expose] def Site.log (s : Site nu) :=
  (List.range (s.event.tr.length + 1)).flatMap fun i => (s.query i).chain.log

@[expose] def jobSites : History → List (Job E nu) → List (Merge E nu) → List (Site nu)
  | _, [], _ => []
  | h, (a,none) :: js, es => jobSites (h.push (.pass (holoClaimWords a))) js es
  | _, (_,some _) :: _, [] => []
  | h, (a,some b) :: js, e :: es =>
    let r := (h.combine a b).rounds (e.tr.map Prod.fst).reverse
    ⟨h,e⟩ :: jobSites (r.push (.close (Scaled.limbs e.gamma))) js es

@[expose] def sites (reg : Registry nu) :
    NodePath → Tree nu → Receipt E → List (Site nu)
  | _, .leaf _, _ => []
  | p, .join l r, ms =>
    match replayTreeFS384 reg (false :: p) l ms with
    | none => []
    | some x =>
      match replayTreeFS384 reg (true :: p) r x.rest with
      | none => []
      | some y =>
        match checkJoinFS384 p l.arity r.arity x.front y.front y.rest with
        | none => []
        | some z =>
          sites reg (false :: p) l ms ++ sites reg (true :: p) r x.rest ++
            jobSites (.start (origin l.arity r.arity x.front y.front))
              (align x.front.pending y.front.pending) z.events

private theorem jobLengths (p : NodePath) (seed : Digest384)
    (js : List (Job E nu)) (ms : Receipt E) (z : Replay E nu)
    (run : checkJobsWithCoins fsDraw p seed js ms = some z) :
    ∀ e ∈ z.events, e.tr.length = nu + nu := by
  induction js generalizing seed ms z with
  | nil =>
    rw [checkJobsWithCoins] at run
    cases run
    simp
  | cons j js ih =>
    obtain ⟨a,_|b⟩ := j
    · rw [checkJobsWithCoins] at run
      obtain ⟨w,ran,rfl⟩ := Option.map_eq_some_iff.mp run
      exact ih _ _ w ran
    cases ms with
    | nil => contradiction
    | cons m ms =>
      rw [checkJobsWithCoins] at run
      split at run
      · obtain ⟨out,ok,ran⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨w,hr,rfl⟩ := Option.map_eq_some_iff.mp ran
        exact List.forall_mem_cons.mpr
          ⟨(foldHoloStructureClaims_spec D _ _ _ _ out ok).1,ih _ _ w hr⟩
      · contradiction

@[expose] def Apart (s t : Site nu) : Prop :=
  s.event.path ≠ t.event.path ∨ s.prior.index < t.prior.index

private theorem jobSpec (p : NodePath) (h : History)
    (js : List (Job E nu)) (es : List (Merge E nu))
    (causal : FsJobsCausal p h.digest js es) (len : ∀ e ∈ es, e.tr.length = nu + nu) :
    let xs := jobSites h js es
    xs.map Site.event = es ∧ xs.Pairwise Apart ∧
    ∀ s ∈ xs, s.Valid ∧ s.event.path = p ∧ h.index ≤ s.prior.index ∧
      s.prior.origin = h.origin := by
  induction js generalizing h es with
  | nil =>
    change es = [] at causal
    subst es
    simp [jobSites]
  | cons j js ih =>
    obtain ⟨a,_|b⟩ := j
    · let next := h.push (.pass (holoClaimWords a))
      obtain ⟨ev,ap,vs⟩ := ih next es causal len
      refine ⟨ev,ap,?_⟩
      intro s m
      obtain ⟨v,path,lt,o⟩ := vs s m
      exact ⟨v,path,Nat.le_of_succ_le lt,o⟩
    cases es with
    | nil => contradiction
    | cons e es =>
      rw [FsJobsCausal] at causal
      obtain ⟨path,left,right,_,v,rest⟩ := causal
      let r := (h.combine a b).rounds (e.tr.map Prod.fst).reverse
      let next := r.push (.close (Scaled.limbs e.gamma))
      have eq : r.digest =
          (e.tr.map Prod.fst).foldl nextRound
            (CircuitFS.step h.digest 0x5452454552484f31 (holoClaimWords a ++ holoClaimWords b)) := by
        unfold r
        rw [History.rounds_digest,List.reverse_reverse]
        rfl
      have c : FsJobsCausal p next.digest js es := by
        change FsJobsCausal p (CircuitFS.step r.digest 0x5452454547414d31 (Scaled.limbs e.gamma)) js es
        rw [eq]
        exact rest
      have idx : next.index = h.index + 1 :=
        congrArg Nat.succ (History.rounds_position (h.combine a b) (e.tr.map Prod.fst).reverse).1
      have ori : next.origin = h.origin :=
        (History.rounds_position (h.combine a b) (e.tr.map Prod.fst).reverse).2
      obtain ⟨ev,ap,vs⟩ := ih next es c (fun _ m => len _ (.tail _ m))
      let head : Site nu := ⟨h,e⟩
      change (head :: jobSites next js es).map _ = _ ∧ _ ∧ _
      refine ⟨congrArg (e :: ·) ev,List.pairwise_cons.mpr ⟨?_,ap⟩,
        List.forall_mem_cons.mpr ⟨⟨⟨v,len e (.head _)⟩,path,Nat.le_refl _,rfl⟩,?_⟩⟩
      · intro t m
        exact .inr (idx ▸ (vs t m).2.2.1 : h.index + 1 ≤ t.prior.index)
      · intro t m
        obtain ⟨vt,pt,lt,ot⟩ := vs t m
        rw [idx] at lt
        exact ⟨vt,pt,Nat.le_of_succ_le lt,ot.trans ori⟩

private theorem desc_ne (p : NodePath) (b : Bool) (a c : NodePath) :
    a ++ b :: p ≠ c ++ (!b) :: p := by
  intro eq
  have rev := congrArg List.reverse eq
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rev
  have bad := (List.cons.inj (List.append_cancel_left rev)).1
  cases b <;> contradiction

private theorem apart_descendants (s t : Site nu) (p a b : NodePath)
    (left : s.event.path = a ++ false :: p) (right : t.event.path = b ++ true :: p) :
    Apart s t := by
  left
  rw [left,right]
  exact desc_ne p false a b

private theorem proper (p : NodePath) (b : Bool) (a : NodePath) : a ++ b :: p ≠ p := by
  intro eq
  have h := congrArg List.length eq
  rw [List.length_append,List.length_cons] at h
  omega

theorem sites_of_causal (reg : Registry nu) (p : NodePath) (t : Tree nu) (ms : Receipt E)
    (es : List (Merge E nu)) (causal : FsTreeCausal reg p t ms es) :
    let xs := sites reg p t ms
    xs.map Site.event = es ∧ xs.Pairwise Apart ∧
    ∀ s ∈ xs, s.Valid ∧ ∃ a, s.event.path = a ++ p := by
  induction t generalizing p ms es with
  | leaf =>
    change es = [] at causal
    subst es
    simp [sites]
  | join l r il ir =>
    rw [FsTreeCausal,Shared.FsTreeCausal] at causal
    obtain ⟨x,y,z,hx,hy,hz,rfl,cx,cy,cz⟩ := causal
    obtain ⟨ex,ax,vx⟩ := il _ _ _ cx
    obtain ⟨ey,ay,vy⟩ := ir _ _ _ cy
    have len : ∀ e ∈ z.events, e.tr.length = nu + nu := by
      rw [checkJoinFS384,checkJoinWithCoins] at hz
      split at hz
      · contradiction
      obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp hz
      exact jobLengths _ _ _ _ _ run
    obtain ⟨ez,az,vz⟩ := jobSpec p (.start (origin l.arity r.arity x.front y.front)) _ _ cz len
    simp only [sites,hx,hy,hz,List.map_append,ex,ey,ez,List.pairwise_append,ax,ay,az,
      true_and,List.forall_mem_append]
    refine ⟨⟨?_,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩
    · intro s hs t ht
      obtain ⟨a,ha⟩ := (vx s hs).2
      obtain ⟨b,hb⟩ := (vy t ht).2
      exact apart_descendants s t p a b ha hb
    · constructor
      · intro s hs t ht
        obtain ⟨a,ha⟩ := (vx s hs).2
        left
        rw [ha,(vz t ht).2.1]
        exact proper _ _ _
      · intro s hs t ht
        obtain ⟨a,ha⟩ := (vy s hs).2
        left
        rw [ha,(vz t ht).2.1]
        exact proper _ _ _
    · intro s hs
      obtain ⟨v,a,h⟩ := vx s hs
      exact ⟨v,a ++ [false],by rw [h,List.append_assoc,List.singleton_append]⟩
    · intro s hs
      obtain ⟨v,a,h⟩ := vy s hs
      exact ⟨v,a ++ [true],by rw [h,List.append_assoc,List.singleton_append]⟩
    · intro s hs
      exact ⟨(vz s hs).1,[],(vz s hs).2.1⟩

@[expose] def Site.keys (s : Site nu) :=
  (List.range (s.event.tr.length + 1)).map fun i => (s.query i).chain.digest

@[expose] def Site.inputs (s : Site nu) :=
  (List.range (s.event.tr.length + 1)).map fun i => (s.query i).input

theorem digest_inputs (xs : List (Site nu)) :
    (xs.flatMap Site.inputs).map Input.digest = xs.flatMap Site.keys := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.flatMap_cons]
    simp only [Site.inputs,Site.keys,List.map_map,Function.comp_def,Query.input_digest]

private theorem site_log {s : Site nu} {xs : List (Site nu)} (mem : s ∈ xs)
    {i : Nat} (hi : i < s.event.tr.length + 1) :
    (s.query i).chain.log ⊆ xs.flatMap Site.log := by
  intro input h
  exact List.mem_flatMap.mpr ⟨s,mem,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,h⟩⟩

private theorem positions {s t : Site nu} {i j : Nat}
    (hi : i < s.event.tr.length + 1) (hj : j < t.event.tr.length + 1)
    (eq : s.query i = t.query j) : s.prior = t.prior ∧ i = j := by
  have h := congrArg (fun q : Query nu => q.rev.length) eq
  simp only [Site.query,List.length_reverse,List.length_map,List.length_take,
    Nat.min_eq_left (Nat.le_of_lt_succ hi),Nat.min_eq_left (Nat.le_of_lt_succ hj)] at h
  exact ⟨congrArg Query.prior eq,h⟩

/-- Equal keys at distinct occurrences identify a repeated pair of join
frames at different paths. The position in the job list and the round
position must both agree. -/
theorem repeated {xs : List (Site nu)} (clean : ¬ Collision (xs.flatMap Site.log))
    {s t : Site nu} (hs : s ∈ xs) (ht : t ∈ xs) (ap : Apart s t) {i j : Nat}
    (hi : i < s.event.tr.length + 1) (hj : j < t.event.tr.length + 1)
    (eq : (s.query i).chain.digest = (t.query j).chain.digest) :
    s.event.path ≠ t.event.path ∧ s.prior.origin = t.prior.origin ∧
    s.prior.index = t.prior.index ∧ i = j := by
  have h := Query.inj (History.inj clean _ _ (site_log hs hi) (site_log ht hj) eq)
  obtain ⟨same,rfl⟩ := positions hi hj h
  have idx := congrArg History.index same
  exact ⟨ap.resolve_right (Nat.not_lt_of_ge (Nat.le_of_eq idx.symm)),
    congrArg History.origin same,idx,rfl⟩

end MergeRom

/-- Frames need only distinguish paths which actually contain merges.
Siblings with identical frames do not satisfy this premise. -/
theorem fsTree_distinct_queries_of_no_collision (reg : Registry nu)
    (p : NodePath) (t : Tree nu) (ms : Receipt E) (z : Checked E nu)
    (run : replayTreeFS384 reg p t ms = some z)
    (clean : ¬ Collision ((sites reg p t ms).flatMap Site.log))
    (separate : ∀ a ∈ sites reg p t ms, ∀ b ∈ sites reg p t ms,
      a.event.path ≠ b.event.path → a.prior.origin ≠ b.prior.origin) :
    ((sites reg p t ms).flatMap Site.keys).Nodup := by
  obtain ⟨_,ap,_⟩ := sites_of_causal _ _ _ _ _ (replayTreeFS384_sound _ _ _ _ _ run).2
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro s hs
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.nodup_range)
    intro i j hi hj ne eq
    have a := List.mem_range.mp hi
    have b := List.mem_range.mp hj
    exact ne (positions a b
      (Query.inj (History.inj clean _ _ (site_log hs a) (site_log hs b) eq))).2
  · refine List.Pairwise.imp_of_mem ?_ ap
    intro s t hs ht apart x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    obtain ⟨path,same,_⟩ := repeated clean hs ht apart (List.mem_range.mp hi)
      (List.mem_range.mp hj) eq
    exact separate s hs t ht path same

namespace MergeRom

/-- The information available before one oracle reply. No suffix, current
answer, terminal evaluation or continuation is used in the test. -/
inductive Move (nu : Nat) where
  | rho (a b : Claim E nu)
  | round (a b : Claim E nu) (rho : E) (pref : Transcript E) (msg : E × E)

@[expose] def Move.risk (reg : Registry nu) : Move nu → E → Bool
  | .rho a b, x =>
    match reg.lookup a.vk with
    | none => false
    | some g => decide (¬ GoodHoloRho D g.key.matrix a b x)
  | .round a b r pref msg, x =>
    match reg.lookup a.vk with
    | none => false
    | some g =>
      let cl := batch D a b r
      let live := (holoFold_rbrGhost D gf192_cancel a.vk g.key.matrix cl).Live
        (holoBatchTarget D a.vk cl)
      decide (pref.length < nu + nu ∧ ¬ live pref ∧ live (pref ++ [(msg,x)]))

/-- The per-question refinement of the two terms in `badMerge_bound`.
A combiner costs one and a round costs two, independent of the suffix. -/
theorem risk_bound (reg : Registry nu) (move : Move nu) (pool : List E) (nd : pool.Nodup) :
    (pool.filter fun x => move.risk reg x).length ≤ (if nu = 0 then 1 else 2) := by
  cases move with
  | rho a b =>
    cases hit : reg.lookup a.vk with
    | none =>
      simp only [Move.risk,hit]
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)]
      exact Nat.zero_le _
    | some g =>
      simp only [Move.risk,hit]
      refine Nat.le_trans (holoTwoClaim_notGoodRho_le_one D gf192_cancel g.key.matrix a b pool nd) ?_
      split <;> decide
  | round a b rho pref msg =>
    cases hit : reg.lookup a.vk with
    | none =>
      simp only [Move.risk,hit]
      rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)]
      exact Nat.zero_le _
    | some g =>
      let cl := batch D a b rho
      let ghost := holoFold_rbrGhost D gf192_cancel a.vk g.key.matrix cl
      let v := holoBatchTarget D a.vk cl
      let live := ghost.Live v
      let danger := (Move.round a b rho pref msg).risk reg
      have spec (x : E) (h : danger x = true) :
          pref.length < nu + nu ∧ ¬ live pref ∧ live (pref ++ [(msg,x)]) := by
        unfold danger at h
        rw [Move.risk,hit] at h
        exact of_decide_eq_true h
      by_cases any : ∃ x ∈ pool, danger x = true
      · obtain ⟨x,_,hx⟩ := any
        obtain ⟨lt,dead,_⟩ := spec x hx
        rw [ite_eq_right (by omega : ¬ nu = 0)]
        exact ghost.flip_bound v pref msg lt dead (pool.filter danger)
          ((nodup_iff _).mpr (nd.filter _)) (fun y h nh => nh (spec y (List.mem_filter.mp h).2).2.2)
      · rw [List.filter_eq_nil_iff.mpr (fun x m h => any ⟨x,m,h⟩)]
        exact Nat.zero_le _

/-- The actual merge prefix can be reconstructed from the full question,
even if the same key occurs under another copy of the subtree. -/
@[expose] def Query.move (q : Query nu) : Move nu :=
  match q.rev with
  | [] => .rho q.a q.b
  | m :: ms =>
    let seed := (q.prior.combine q.a q.b).digest
    .round q.a q.b (CircuitFS.sample seed) (replay seed ms.reverse) m

private theorem replay_pref (seed : Digest384) (p suf : Transcript E)
    (h : p ++ suf = replay seed ((p ++ suf).map Prod.fst)) :
    replay seed (p.map Prod.fst) = p := by
  induction p generalizing seed with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append,List.map_cons,replay,List.cons.injEq] at h
    exact congr (congrArg List.cons h.1.symm) (ih _ h.2)

private theorem query_at (s : Site nu) (v : s.Valid)
    (p : Transcript E) (msg : E × E) (x : E) (suf : Transcript E)
    (split : s.event.tr = p ++ (msg,x) :: suf) :
    let q := s.query (p.length + 1)
    q.move = .round s.event.left s.event.right s.event.rho p msg ∧
    CircuitFS.sample q.chain.digest = x := by
  let seed := (s.prior.combine s.event.left s.event.right).digest
  have actual : s.event.tr = replay seed (s.event.tr.map Prod.fst) := v.1.2
  have coin := replay_at seed _ p msg x suf (actual.symm.trans split)
  rw [split] at actual
  have hp := replay_pref seed p _ actual
  have hr : CircuitFS.sample seed = s.event.rho := v.1.1.symm
  have take : s.event.tr.take (p.length + 1) = p ++ [(msg,x)] := by
    rw [split,← List.singleton_append,← List.append_assoc]
    have h : p.length + 1 = (p ++ [(msg,x)]).length := by simp
    rw [h,List.take_left]
  simp only [Site.query,take,List.map_append,List.map_cons,List.map_nil,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  constructor
  · change Move.round _ _ (CircuitFS.sample seed) (replay seed (p.map Prod.fst).reverse.reverse)
        msg = _
    rw [List.reverse_reverse,hr,hp]
  · rw [Query.chain,History.rounds_digest]
    simp only [List.reverse_cons,List.reverse_reverse,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact coin.symm

theorem bad_query (reg : Registry nu) (s : Site nu) (v : s.Valid)
    (bad : s.event.Bad reg) :
    ∃ i < s.event.tr.length + 1, let q := s.query i
      q.move.risk reg (CircuitFS.sample q.chain.digest) = true := by
  obtain ⟨g,hg,err⟩ := bad
  rcases err with wrong | flip
  · refine ⟨0,Nat.succ_pos _,?_⟩
    change (Move.rho s.event.left s.event.right).risk reg
      (CircuitFS.sample (s.prior.combine s.event.left s.event.right).digest) = true
    rw [Move.risk,hg]
    exact decide_eq_true (v.1.1 ▸ wrong)
  · apply Classical.byContradiction
    intro none
    apply flip
    intro p mc suf split live
    apply Classical.byContradiction
    intro dead
    obtain ⟨m,x⟩ := mc
    have len := v.2
    rw [split,List.length_append,List.length_cons] at len
    refine none ⟨p.length + 1,by rw [v.2]; omega,?_⟩
    obtain ⟨move,coin⟩ := query_at s v p m x suf split
    dsimp only
    rw [move,coin,Move.risk,hg]
    exact decide_eq_true ⟨by omega,dead,live⟩

/-- A classical first-use strategy may choose the next move using all
earlier fresh replies. Skips pad the budget and can also represent calls
that do not sample a field element. -/
abbrev Plan (ν : Nat) := List E → Option (Move ν)

@[expose] def riskAt (reg : Registry nu) : Option (Move nu) → E → Bool
  | none, _ => false
  | some m, x => m.risk reg x

@[expose] def hit (reg : Registry nu) (ask : Plan nu) : List E → List E → Bool
  | _, [] => false
  | past, x :: xs => riskAt reg (ask past) x || hit reg ask (past ++ [x]) xs

/-- No assumption that a prover finishes a job, issues queries in tree
order, or even chooses a tree before seeing the replies. -/
theorem hit_bound (reg : Registry nu) (ask : Plan nu) (pool : List E)
    (nd : pool.Nodup) (q : Nat) (past : List E) :
    let d := coinDraws pool q
    (d.filter (hit reg ask past)).length * pool.length ≤
      (if nu = 0 then 1 else 2) * q * d.length := by
  induction q generalizing past with
  | zero =>
    intro d
    change (([[]] : List (List E)).filter (hit reg ask past)).length * _ ≤ _
    rw [List.filter_cons_of_neg (by simp [hit]),List.filter_nil,List.length_nil,Nat.zero_mul]
    exact Nat.zero_le _
  | succ q ih =>
    intro d
    let k := if nu = 0 then 1 else 2
    have cap : (pool.filter (riskAt reg (ask past))).length ≤ k := by
      cases h : ask past with
      | none =>
        change (pool.filter fun _ => false).length ≤ k
        rw [List.filter_eq_nil_iff.mpr (fun _ _ => Bool.false_ne_true)]
        exact Nat.zero_le _
      | some move => exact risk_bound reg move pool nd
    rw [Nat.mul_succ,Nat.add_comm _ k]
    refine chargeFirstDraw pool q _ _ _ _ _ (Nat.mul_le_mul_right _ cap) ?_
    intro x clean
    simp only [hit,clean,Bool.false_or]
    exact ih _

/-- Indexed questions identify the exact sponge input. The list records
first reads only. A repeated read uses the entry already present. -/
abbrev Observer (ν : Nat) := List E → Option (Query ν)

@[expose] def issued {α : Type} (ask : List E → Option α) : List E → List E → List (α × E)
  | _, [] => []
  | past, x :: xs =>
    let tail := issued ask (past ++ [x]) xs
    match ask past with
    | none => tail
    | some q => (q,x) :: tail

theorem issued_length {α : Type} (ask : List E → Option α) (past xs : List E) :
    (issued ask past xs).length ≤ xs.length := by
  induction xs generalizing past with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [issued,List.length_cons]
    dsimp only
    split
    · exact Nat.le.step (ih _)
    · exact Nat.succ_le_succ (ih _)

private theorem hit_of_issued {α : Type} (reg : Registry nu) (ask : List E → Option α)
    (view : α → Move nu) (past xs : List E) (q : α) (x : E)
    (mem : (q,x) ∈ issued ask past xs) (bad : (view q).risk reg x = true) :
    hit reg (fun p => (ask p).map view) past xs = true := by
  induction xs generalizing past with
  | nil => contradiction
  | cons y ys ih =>
    rw [hit,Bool.or_eq_true]
    rw [issued] at mem
    cases h : ask past with
    | none =>
      rw [h] at mem
      exact .inr (ih _ mem)
    | some a =>
      rw [h] at mem
      rcases List.mem_cons.mp mem with eq | m
      · cases eq
        exact .inl bad
      · exact .inr (ih _ m)

/-- A typed ideal-oracle replay. Each field element must appear as a
reply to the corresponding pre-answer move, including the actual
earlier messages and replies of that job. The plan can interleave
queries for several jobs, abandon them and revisit a previous record.
No concrete hash function occurs in this condition. -/
structure Answered (seen : List (Move nu × E)) (e : Merge E nu) : Prop where
  length : e.tr.length = nu + nu
  first : (.rho e.left e.right, e.rho) ∈ seen
  next : ∀ p m x suf, e.tr = p ++ (m,x) :: suf →
    (.round e.left e.right e.rho p m,x) ∈ seen

theorem answered_hit (reg : Registry nu) (ask : Plan nu) (xs : List E)
    (e : Merge E nu) (record : Answered (issued ask [] xs) e) (bad : e.Bad reg) :
    hit reg ask [] xs = true := by
  have charge (m : Move nu) (x : E) (mem : (m,x) ∈ issued ask [] xs)
      (risk : m.risk reg x = true) : hit reg ask [] xs = true := by
    simpa only [Option.map_id,id] using hit_of_issued reg ask id [] xs m x mem risk
  obtain ⟨g,hg,wrong | flip⟩ := bad
  · apply charge _ _ record.first
    rw [Move.risk,hg]
    exact decide_eq_true wrong
  apply Classical.byContradiction
  intro none
  apply flip
  intro p mc suf split live
  apply Classical.byContradiction
  intro dead
  obtain ⟨m,x⟩ := mc
  have len := record.length
  rw [split,List.length_append,List.length_cons] at len
  apply none
  apply charge _ _ (record.next p m x suf split)
  rw [Move.risk,hg]
  exact decide_eq_true ⟨by omega,dead,live⟩

/-- Ideal experiment with arbitrary oracle answers. Count every outcome
that selects a bad answered merge, even without requiring final root
acceptance. One list entry is sufficient for any number of replays.
The plan chooses a move before seeing its reply, while the selected merge
can depend on the complete budget of answers. -/
theorem answered_bound (reg : Registry nu) (ask : Plan nu) (pool : List E)
    (nd : pool.Nodup) (q : Nat) (test : List E → Bool)
    (covers : ∀ xs ∈ coinDraws pool q, test xs = true →
      ∃ e, Answered (issued ask [] xs) e ∧ e.Bad reg) :
    let d := coinDraws pool q
    (d.filter test).length * pool.length ≤ (if nu = 0 then 1 else 2) * q * d.length := by
  intro d
  refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hit_bound reg ask pool nd q [])
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro xs mem yes
  obtain ⟨e,record,bad⟩ := covers xs mem yes
  exact answered_hit reg ask xs e record bad

/-- Concrete coupling condition. Each distinct replay input, including
verifier work, must have a recorded fresh answer agreeing with the actual
duplex there. We do not assume that the parsed histories agree. Their
binding follows from the absence of collisions among the logged calls.
All ancestor invocations used in that comparison count in the same log.
This is a condition for a deterministic execution to be represented by
a particular tape, not a distributional statement about the hash. -/
structure Covers (xs : List (Site nu)) (seen : List (Query nu × E)) (log : List Input) : Prop where
  fresh : (seen.map fun x => x.1.input).Nodup
  before : ∀ q x, (q,x) ∈ seen → q.chain.log ⊆ log
  replay : xs.flatMap Site.log ⊆ log
  covered : ∀ s ∈ xs, ∀ input ∈ s.inputs,
    ∃ q, (q,CircuitFS.sample input.digest) ∈ seen ∧ q.input = input

/-- An actual bad merge identifies an answer in the observer's log.
Distinct question histories with equal keys instead expose a collision in
that log. Reuse across paths does not require independent copies of a coin. -/
theorem replay_hit (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked E nu) (accept : decideRoot reg t proof = some z)
    (bad : ∃ e ∈ z.events, e.Bad reg)
    (ask : Observer nu) (xs : List E) (log : List Input)
    (covers : Covers (sites reg [] t proof.merges) (issued ask [] xs) log) :
    Collision log ∨ hit reg (fun p => (ask p).map Query.move) [] xs = true := by
  rw [decideRoot_fs] at accept
  obtain ⟨r,run,accept⟩ := Option.bind_eq_some_iff.mp accept
  obtain ⟨_,_,accept⟩ := Option.bind_eq_some_iff.mp accept
  split at accept
  · cases accept
    obtain ⟨e,mem,err⟩ := bad
    change e ∈ r.events at mem
    obtain ⟨ev,_,valid⟩ := sites_of_causal _ _ _ _ _ (replayTreeFS384_sound _ _ _ _ _ run).2
    rw [← ev] at mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,hi,attack⟩ := bad_query reg s (valid s hs).1 err
    let k := s.query i
    obtain ⟨q,hq,eq⟩ := covers.covered s hs k.input
      (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    by_cases collision : Collision log
    · exact .inl collision
    have state : q.chain.digest = k.chain.digest := by
      rw [← q.input_digest,← k.input_digest,eq]
    rw [Query.input_digest] at hq
    have same : q = k := Query.inj (History.inj collision _ _
      (covers.before q _ hq) (List.Subset.trans (site_log hs hi) covers.replay) state)
    subst q
    exact .inr (hit_of_issued reg ask Query.move [] xs k _ hq attack)
  · contradiction

end MergeRom

/-- Finite classical ROM bridge. The observer may select the tree, proof
and bad merge after the last query. Every witnessed acceptance either has
a collision among its at most q logged calls or lies in a single event
fixed by the pre-answer strategy. Count that event directly over fresh
uniform answer tapes. The transfer to the concrete receiver uses agreement
on keys actually read, without asserting that fixed Keccak is random. -/
theorem fsTree_rom_merge_soundness (reg : Registry nu) (ask : Observer nu)
    (pool : List E) (nd : pool.Nodup) (q : Nat) :
    let d := coinDraws pool q
    let event := hit reg (fun p => (ask p).map Query.move) []
    (d.filter event).length * pool.length ≤ (4 * nu + 1) * q * d.length ∧
    ∀ xs ∈ d, ∀ (t : Tree nu) (proof : RootProof) (z : Checked E nu),
      decideRoot reg t proof = some z → (∃ e ∈ z.events, e.Bad reg) →
      ∀ log : List Input, log.length ≤ q → Covers (sites reg [] t proof.merges) (issued ask [] xs) log →
      (log.length ≤ q ∧ Collision log) ∨ event xs = true := by
  intro d event
  constructor
  · exact Nat.le_trans (hit_bound reg _ pool nd q [])
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by split <;> omega)))
  intro xs _ t proof z ok bad log cap covers
  exact (replay_hit reg t proof z ok bad ask xs log covers).imp_left
    (fun h => ⟨cap,h⟩)

namespace MergeRom

/-- Construct the checked frontier and its addressed event stream in the
same postorder pass, without replaying children at every ancestor. -/
@[expose] def collect (reg : Registry nu) :
    NodePath → Tree nu → Receipt E → Option (Checked E nu × List (Site nu))
  | _, .leaf l, ms => (checkLeaf reg l ms).map fun z => (z,[])
  | p, .join l r, ms => do
    let (x,xs) ← collect reg (false :: p) l ms
    let (y,ys) ← collect reg (true :: p) r x.rest
    let z ← checkJoinFS384 p l.arity r.arity x.front y.front y.rest
    let zs := jobSites (.start (origin l.arity r.arity x.front y.front))
      (align x.front.pending y.front.pending) z.events
    return ({ z with events := x.events ++ y.events ++ z.events },xs ++ ys ++ zs)

theorem collect_spec (reg : Registry nu) (p : NodePath) (t : Tree nu) (ms : Receipt E) :
    collect reg p t ms = (replayTreeFS384 reg p t ms).map fun z => (z,sites reg p t ms) := by
  induction t generalizing p ms with
  | leaf => rfl
  | join l r il ir =>
    rw [collect,il,sites]
    have e : replayTreeFS384 reg p (.join l r) ms =
        (replayTreeFS384 reg (false :: p) l ms).bind fun x =>
          (replayTreeFS384 reg (true :: p) r x.rest).bind fun y =>
            (checkJoinFS384 p l.arity r.arity x.front y.front y.rest).map fun z =>
              { z with events := x.events ++ y.events ++ z.events } := by
      rw [replayTreeFS384,Shared.replayTreeFS384,Shared.replayTreeWithCoins]
      rfl
    rw [e]
    cases replayTreeFS384 reg (false :: p) l ms with
    | none => rfl
    | some x =>
      simp only [Option.map_some,bind,Option.bind_some]
      rw [ir]
      cases replayTreeFS384 reg (true :: p) r x.rest with
      | none => rfl
      | some y =>
        simp only [Option.map_some,Option.bind_some]
        cases checkJoinFS384 p l.arity r.arity x.front y.front y.rest <;> rfl

@[expose] def separated (xs : List (Site nu)) : Bool :=
  xs.all fun s => xs.all fun t =>
    decide (s.event.path = t.event.path ∨ s.prior.origin ≠ t.prior.origin)

end MergeRom

/-- An optional admission policy for callers that need distinct challenge
keys. It adds no wire fields or changes to the original transcript. -/
@[expose] def decideRootDistinct (reg : Registry nu) (t : Tree nu) (proof : RootProof) :
    Option (Checked E nu) := do
  let (z,xs) ← collect reg [] t proof.merges
  if !separated xs then none else
    let pending ← prepare reg z.front.pending
    if z.rest.isEmpty && MultiVk.verify (frontierDigest384 t.arity z.front) pending proof.rounds then
      some (finishRoot z pending.length)
    else none

theorem decideRootDistinct_spec (reg : Registry nu) (t : Tree nu) (proof : RootProof) :
    decideRootDistinct reg t proof =
      if separated (sites reg [] t proof.merges) then decideRoot reg t proof else none := by
  rw [decideRootDistinct,collect_spec,decideRoot_fs]
  cases replayTreeFS384 reg [] t proof.merges with
  | none => cases separated (sites reg [] t proof.merges) <;> rfl
  | some z =>
    simp only [Option.map_some,bind,Option.bind_some]
    cases separated (sites reg [] t proof.merges) <;> rfl

theorem decideRootDistinct_sound (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked E nu) (ok : decideRootDistinct reg t proof = some z)
    (clean : ¬ Collision ((sites reg [] t proof.merges).flatMap Site.log)) :
    decideRoot reg t proof = some z ∧ ((sites reg [] t proof.merges).flatMap Site.keys).Nodup := by
  rw [decideRootDistinct_spec] at ok
  split at ok
  · rename_i check
    refine ⟨ok,?_⟩
    rw [decideRoot_fs] at ok
    obtain ⟨r,run,_⟩ := Option.bind_eq_some_iff.mp ok
    apply fsTree_distinct_queries_of_no_collision reg [] t proof.merges r run clean
    intro a ha b hb ne
    exact (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check a ha) b hb)).resolve_left ne
  · contradiction

/-- Distinctness of the exact pre-squeeze inputs follows from that of
the 384-bit states. Count one combiner and exactly two rounds per matrix
variable for each actual matching job. -/
theorem decideRootDistinct_inputs (reg : Registry nu) (t : Tree nu) (proof : RootProof)
    (z : Checked E nu) (ok : decideRootDistinct reg t proof = some z)
    (clean : ¬ Collision ((sites reg [] t proof.merges).flatMap Site.log)) :
    let inputs := (sites reg [] t proof.merges).flatMap Site.inputs
    inputs.Nodup ∧ inputs.length = (nu + nu + 1) * z.events.length := by
  obtain ⟨accepted,nd⟩ := decideRootDistinct_sound reg t proof z ok clean
  rw [← digest_inputs,List.Nodup,List.pairwise_map] at nd
  refine ⟨nd.imp (fun h e => h (congrArg Input.digest e)),?_⟩
  rw [decideRoot_fs] at accepted
  obtain ⟨r,run,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp accepted
  split at accepted
  · cases accepted
    obtain ⟨ev,_,valid⟩ := sites_of_causal _ _ _ _ _ (replayTreeFS384_sound _ _ _ _ _ run).2
    change _ = _ * r.events.length
    rw [← ev,List.length_map]
    generalize sites reg [] t proof.merges = xs at valid ⊢
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,
        ih (fun _ h => valid _ (.tail _ h)),Site.inputs,List.length_map,
        List.length_range,(valid s (.head _)).1.2,Nat.add_comm (nu + nu + 1)]
  · contradiction

namespace Regression

/-- Two occurrences, one first-read entry, and the entire shared
ancestor log. The scalar job's only challenge is the combiner. -/
theorem repeated_read_witness :
    let p : Fin 0 → E := fun _ => gf192RingModel.zero
    let a : Claim E 0 := ⟨scalarRouter.vk,p,p,gf192RingModel.one⟩
    let f := frontier readSpec.semVk [] 4 [6,0,0,7,0,0] [a]
    let h := History.start (origin 0 0 f f)
    let q : Query 0 := ⟨h,a,a,[]⟩
    let x := CircuitFS.sample q.chain.digest
    let l : Site 0 := ⟨h,⟨[false],a,a,x,[],gf192RingModel.one⟩⟩
    let r : Site 0 := ⟨h,⟨[true],a,a,x,[],gf192RingModel.one⟩⟩
    let ask : Observer 0 := fun _ => some q
    l.Valid ∧ r.Valid ∧ Apart l r ∧
      Covers [l,r] (issued ask [] [x]) q.chain.log ∧
      q.chain.log.length = 4 ∧ l.inputs = r.inputs := by
  intro p a f h q x l r ask
  refine ⟨⟨⟨rfl,rfl⟩,rfl⟩,⟨⟨rfl,rfl⟩,rfl⟩,.inl (by decide),?_,rfl,rfl⟩
  change Covers [l,r] [(q,x)] q.chain.log
  constructor
  · exact List.nodup_cons.mpr ⟨(fun h => nomatch h),List.nodup_nil⟩
  · intro u y mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact List.Subset.refl _
  · change (q.chain.log ++ []) ++ ((q.chain.log ++ []) ++ []) ⊆ q.chain.log
    simp
  · intro s hs input mem
    rcases List.mem_cons.mp hs with rfl | hs
    · change input ∈ [q.input] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨q,.head _,rfl⟩
    · obtain rfl := List.mem_singleton.mp hs
      change input ∈ [q.input] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨q,.head _,rfl⟩

/-- A zero combiner drops the entire right claim. The observer sees the
false claim and the two actual round messages under the registered key.
This is a witness of the charged event, not an assertion of acceptance. -/
theorem answered_bad_witness :
    let p : Fin 1 → E := fun _ => gf192RingModel.zero
    let v := Aurora.Proof.MBP.mle2 D cold.matrix p p
    let a : Claim E 1 := ⟨cold.vk,p,p,v⟩
    let b : Claim E 1 := ⟨cold.vk,p,p,gf192RingModel.add v gf192RingModel.one⟩
    let m := (gf192RingModel.zero,gf192RingModel.one)
    let c := (m,gf192RingModel.zero)
    let e : Merge E 1 := ⟨[],a,b,gf192RingModel.zero,[c,c],gf192RingModel.one⟩
    let ask : Plan 1 := fun past => match past with
      | [] => some (.rho a b)
      | r :: xs => some (.round a b r (xs.map fun x => (m,x)) m)
    let xs := [gf192RingModel.zero,gf192RingModel.zero,gf192RingModel.zero]
    Answered (issued ask [] xs) e ∧ e.Bad coldRegistry ∧
      hit coldRegistry ask [] xs = true := by
  intro p v a b m c e ask xs
  have recorded : Answered (issued ask [] xs) e := by
    refine ⟨rfl,.head _,?_⟩
    intro pref msg x suf split
    change [c,c] = pref ++ (msg,x) :: suf at split
    cases pref with
    | nil =>
      obtain ⟨h,_⟩ := List.cons.inj split
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact .tail _ (.head _)
    | cons mc rest =>
      obtain ⟨rfl,tail⟩ := List.cons.inj split
      cases rest with
      | nil =>
        obtain ⟨h,_⟩ := List.cons.inj tail
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact .tail _ (.tail _ (.head _))
      | cons _ rest =>
        have no := (List.cons.inj tail).2
        cases rest <;> cases no
  have bad : e.Bad coldRegistry := by
    refine ⟨coldGear,cold_lookup,.inl ?_⟩
    change ¬ GoodHoloRho D cold.matrix a b gf192RingModel.zero
    intro good
    have wrong : v = gf192RingModel.add v gf192RingModel.one :=
      (good (by rw [gf192RingModel.zero_mul,gf192RingModel.zero_mul])).2
    have eq := congrArg (gf192RingModel.add (gf192RingModel.neg v)) wrong
    rw [← gf192RingModel.add_assoc,gf192RingModel.add_left_neg,gf192RingModel.zero_add] at eq
    exact (by decide : (0 : UInt64) ≠ 1) (congrArg GF192Word.w0 eq)
  exact ⟨recorded,bad,answered_hit _ _ _ _ recorded bad⟩

/-- Two copies of a read-only two-leaf subtree replay on different paths
and repeat a real combiner key. Four consecutive withdrawals, on the
other hand, use distinct join frames and all nine challenge keys differ. -/
@[expose] def checkTreeRomBridge : Bool := Id.run do
  let read : Registry 0 := ⟨readSpec,[readGear]⟩
  let p : LeafPorts := ⟨readSpec.semVk,[6,0,0,7,0,0],[]⟩
  let salts : Scaled384.SaltSource := fun s i => ⟨UInt64.ofNat s,UInt64.ofNat i,3,4,5,6⟩
  let a := Tree.leaf (makeLeaf readStatement p readGear.key readTables salts)
  let dup := (a.join a).join (a.join a)
  let receipt := proveTree read dup
  let some _ := decideRoot read dup receipt | return false
  let some (_, [x,y,root]) := collect read [] dup receipt.merges | return false
  let t := ((Tree.leaf (coldLeaf 100 98)).step (coldLeaf 98 96)).join
    ((Tree.leaf (coldLeaf 96 94)).step (coldLeaf 94 92))
  let proof := proveTree coldRegistry t
  let some z := decideRootDistinct coldRegistry t proof | return false
  let some (_,qs) := collect coldRegistry [] t proof.merges | return false
  let keys := qs.flatMap Site.keys
  let calls := ([x,y,root].flatMap Site.log).eraseDups
  return x.event.path == [false] && y.event.path == [true] && x.keys.length == 1 &&
    x.keys == y.keys && decide (x.inputs = y.inputs) &&
    decide (calls.map Input.digest).Nodup && (decideRootDistinct read dup receipt).isNone &&
    z.events.length == 3 && keys.length == 9 && decide keys.Nodup

end Regression
end Aurora.Proof.ArbitraryVkTreePcd
end
