module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
public import Aurora.MicroKernel.AurmGoalDigest
public import Aurora.MicroKernel.AurmRulesDigest

/-!
# Checking a goal the caller already has

`verifyAurmBundle` accepts a file that contains some valid conversion between
two terms of its own choosing under definitions of its own choosing. The
functions here bind the caller's statement.

* `verifyAurmClaim` replays a bundle and returns what it establishes as three
  digests and a trust ceiling. `verifyAurmGoalDigest` compares that with a
  goal the caller supplies. They follow `aurm_verify_claim` and
  `aurm_verify_goal` of the C verifier.
* `verifyAurmGoalTerms` compares the terms and definitions read back from
  the bundle with the caller's own, with no digest in between.

`verifyAurmGoalDigest_sound` states what acceptance of a digest goal gives,
and `verifyAurmGoalDigest_for` what it gives a caller who computed the three
digests from terms and definitions in hand: the conversion between those
terms under those definitions, or a named Keccak-384 collision.
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge
open Aurora.Proof.PresSquares
open Aurora.Prelude (Digest384 digest384Eq digest384Eq_eq_true_iff)

/-! ## A decoded arena holds representable nodes -/

private theorem list_all {α : Type} {f : Nat → Option (α × Nat)} {P : α → Prop}
    (hf : ∀ p x q, f p = some (x, q) → P x) :
    ∀ (n pos : Nat) (acc xs : List α) (next : Nat), decodeListWith f n pos acc = some (xs, next) →
      (∀ x ∈ acc, P x) → (∀ x ∈ xs, P x) ∧ xs.length = acc.length + n
  | 0, pos, acc, xs, next, h, ha => by
    rw [decodeListWith] at h
    cases Option.some.inj h
    exact ⟨fun x hx => ha x (List.mem_reverse.mp hx), List.length_reverse⟩
  | n + 1, pos, acc, xs, next, h, ha => by
    rw [decodeListWith] at h
    cases he : f pos with
    | none => rw [he] at h; cases h
    | some r =>
      obtain ⟨x, p⟩ := r
      rw [he] at h
      obtain ⟨all, len⟩ := list_all hf n p (x :: acc) xs next h (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hf pos _ p he
        · exact ha y hy)
      exact ⟨all, by rw [len, List.length_cons]; omega⟩

private theorem array_all {α : Type} {f : Nat → Nat → Option (α × Nat)} {P : α → Prop}
    (hf : ∀ i p x q, f i p = some (x, q) → P x) :
    ∀ (n pos : Nat) (acc xs : Array α) (next : Nat), decodeArrayWith f n pos acc = some (xs, next) →
      (∀ x ∈ acc, P x) → ∀ x ∈ xs, P x
  | 0, pos, acc, xs, next, h, ha => by
    rw [decodeArrayWith] at h
    cases Option.some.inj h
    exact ha
  | n + 1, pos, acc, xs, next, h, ha => by
    rw [decodeArrayWith] at h
    obtain ⟨⟨x, p⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
    exact array_all hf n p (acc.push x) xs next h (by
      intro y hy
      rcases Array.mem_push.mp hy with hy | rfl
      · exact ha y hy
      · exact hf _ _ _ _ he)

private theorem opOfWords_some {ws : List UInt64} {op : AuroraOp} (h : opOfWords ws = some op) :
    op.fields = ws.map UInt64.toNat ∧ camArityFits op = true := by
  unfold opOfWords at h
  obtain ⟨op', _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, g, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have c := wireGuard_of_some g
  simp only [Bool.and_eq_true, beq_iff_eq] at c
  exact c

private theorem nodeOfFrame_fits {ws : List UInt64} {w : UInt64} {h : UInt8}
    {kids : List (Nat × Nat)} {nd : AurmCamNode} (node : nodeOfFrame ws w h kids = some nd)
    (nf : ws.length ≤ 257) (nk : kids.length ≤ 255)
    (hk : ∀ e ∈ kids, e.1 < 18446744073709551616 ∧ e.2 < 65536) : camFits nd = true := by
  unfold nodeOfFrame at node
  obtain ⟨_, _, node⟩ := Option.bind_eq_some_iff.mp node
  cases hop : opOfWords ws with
  | some op =>
    rw [hop] at node
    obtain ⟨_, g, node⟩ := Option.bind_eq_some_iff.mp node
    cases Option.some.inj node
    obtain ⟨hf, ha⟩ := opOfWords_some hop
    have hv := wireGuard_of_some g
    simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq]
    refine ⟨⟨⟨⟨?_, ?_⟩, nk⟩, hk⟩, ha, beq_iff_eq.mp hv⟩
    · rw [hf, List.length_map]
      exact nf
    · intro x hx
      rw [hf] at hx
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
      have := u.toNat_lt
      omega
  | none =>
    rw [hop] at node
    dsimp only at node
    split at node
    · obtain ⟨_, _, node⟩ := Option.bind_eq_some_iff.mp node
      cases Option.some.inj node
      simp only [camFits, camWidthFits, Bool.and_true, decide_eq_true_eq]
      exact UInt64.toNat_lt _
    · cases node

private theorem decodeCamNode_fits {bs : ByteArray} {p q : Nat} {nd : AurmCamNode}
    (h : decodeCamNode bs p = some (nd, q)) : camFits nd = true := by
  unfold decodeCamNode at h
  obtain ⟨⟨n, p1⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, gn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ws, p2⟩, hws, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨w, p3⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨hb, p4⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ar, p5⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨kids, p6⟩, hkids, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨nd', node, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have lw := (list_all (P := fun _ => True) (fun _ _ _ _ => trivial) n p1 [] ws p2 hws
    (by intro x hx; cases hx)).2
  obtain ⟨ek, lk⟩ := list_all (f := rdEdge bs)
    (P := fun e : Nat × Nat => e.1 < 18446744073709551616 ∧ e.2 < 65536) (by
      intro pos e r he
      unfold rdEdge at he
      obtain ⟨⟨k, q1⟩, _, he⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨⟨hh, q2⟩, h16, he⟩ := Option.bind_eq_some_iff.mp he
      cases Option.some.inj he
      exact ⟨by have := k.toNat_lt; omega, rdU16_bound h16⟩) ar.toNat p5 [] kids _ hkids
    (by intro x hx; cases hx)
  have gw := wireGuard_of_some gn
  have ga := ar.toNat_lt
  simp only [List.length_nil, Nat.zero_add] at lw lk
  exact nodeOfFrame_fits node (by omega) (by omega) ek

private theorem cams_fit {bs : ByteArray} :
    ∀ (n pos : Nat) (acc xs : Array AurmCamNode) (next : Nat),
      decodeCamNodesLoop bs n pos acc = some (xs, next) → (∀ nd ∈ acc, camFits nd = true) →
      (∀ nd ∈ xs, camFits nd = true) ∧ xs.size = acc.size + n
  | 0, pos, acc, xs, next, h, ha => by
    rw [decodeCamNodesLoop] at h
    cases Option.some.inj h
    exact ⟨ha, rfl⟩
  | n + 1, pos, acc, xs, next, h, ha => by
    rw [decodeCamNodesLoop] at h
    obtain ⟨⟨nd, p⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨all, len⟩ := cams_fit n p (acc.push nd) xs next h (by
      intro y hy
      rcases Array.mem_push.mp hy with hy | rfl
      · exact ha y hy
      · exact decodeCamNode_fits hn)
    exact ⟨all, by rw [len, Array.size_push]; omega⟩

private theorem envs_fit {bs : ByteArray} {nc n pos next : Nat} {xs : Array AurmEnvEntry}
    (h : decodeEnvLoop bs nc n pos #[] = some (xs, next)) :
    ∀ e ∈ xs, e.symId < 4294967296 ∧ e.bodyH < nc := by
  unfold decodeEnvLoop at h
  obtain ⟨⟨es, q⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  change some (es, q) = some (xs, next) at h
  cases Option.some.inj h
  refine array_all (P := fun e : AurmEnvEntry => e.symId < 4294967296 ∧ e.bodyH < nc) ?_
    n pos #[] _ _ he (by intro e hx; simp at hx)
  intro _ pos e r hentry
  unfold decodeEnvEntry at hentry
  obtain ⟨⟨sid, p1⟩, hsid, hentry⟩ := Option.bind_eq_some_iff.mp hentry
  obtain ⟨⟨body, p2⟩, _, hentry⟩ := Option.bind_eq_some_iff.mp hentry
  obtain ⟨⟨_, p3⟩, _, hentry⟩ := Option.bind_eq_some_iff.mp hentry
  obtain ⟨⟨_, p4⟩, _, hentry⟩ := Option.bind_eq_some_iff.mp hentry
  obtain ⟨_, g, hentry⟩ := Option.bind_eq_some_iff.mp hentry
  cases Option.some.inj hentry
  exact ⟨rdU32_bound hsid, (wireGuard_of_some g).1⟩

/-- What parsing establishes about the arena and the definitions: every node
is representable, every definition names a 32-bit symbol and a handle of the
arena, and every body is closed. -/
theorem decodeAurm_wire {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (ok : decodeAurmWithFlags flags bs = some b) :
    (∀ nd ∈ b.camNodes, camFits nd = true) ∧
    (∀ e ∈ b.envEntries, e.symId < 4294967296 ∧ e.bodyH < b.camNodes.size) ∧
    closedEnvBodies b.camNodes b.envEntries = true := by
  unfold decodeAurmWithFlags at ok
  obtain ⟨⟨b', start, stop⟩, h, eq⟩ := Option.map_eq_some_iff.mp ok
  change b' = b at eq
  subst b'
  unfold decodeAurmWithBounds at h
  iterate 10 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nc, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨camNodes, p⟩, cams, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ne, p⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨envEntries, p⟩, envs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, closed, h⟩ := Option.bind_eq_some_iff.mp h
  iterate 16 obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  obtain ⟨fits, size⟩ := cams_fit nc _ #[] camNodes _ cams (by intro nd hnd; simp at hnd)
  rw [Array.size_empty, Nat.zero_add] at size
  refine ⟨fits, ?_, wireGuard_of_some closed⟩
  change ∀ e ∈ envEntries, e.symId < 4294967296 ∧ e.bodyH < camNodes.size
  rw [size]
  exact envs_fit envs

/-! ## Claims and goals -/

/-- What an accepted bundle establishes, as the C verifier reports it: the
digests of the two conversion endpoints and of the definitions it may
unfold, and its own trust ceiling. As an argument it is the caller's goal,
and its trust is the most the caller accepts. -/
structure AurmGoal where
  lhs : Digest384
  rhs : Digest384
  env : Digest384
  maxTrust : ExecModel
  deriving DecidableEq, Repr

/-- The C compares the two trust digits. -/
theorem execModel_le_wire (a b : ExecModel) :
    a.le b = decide ((execModelToU8 a).toNat ≤ (execModelToU8 b).toNat) := by
  cases a <;> cases b <;> rfl

@[expose] def symbolsIncrease : List Nat → Bool
  | a :: b :: rest => decide (a < b) && symbolsIncrease (b :: rest)
  | _ => true

/-- The two requirements of claim mode beyond acceptance. Definitions are in
strictly increasing symbol order, so one environment has one digest. With the
built-in rules the derivation ends at the fact for the replayed pair, not at
its mirror image. -/
@[expose] def AurmBundle.claimShape (b : AurmBundle) (builtin : Bool) : Bool :=
  symbolsIncrease (b.envEntries.toList.map (·.symId)) &&
  (!builtin || decide (groundArenaDecode b.groundArena b.targetConclH =
    some (convEq b.targetConvLhsH b.targetConvRhsH)))

@[expose] def AurmBundle.goal? (b : AurmBundle) : Option AurmGoal :=
  let ds := termDigests b.camNodes
  match ds[b.targetConvLhsH]?, ds[b.targetConvRhsH]? with
  | some l, some r => some ⟨l, r, envDigestOf ds b.envEntries, b.maxTrust⟩
  | _, _ => none

/-- Replay a bundle and report what it establishes. With no pin the built-in
rules apply and the file carries flag 0. With a pin the file carries flag 1
and its rule table must have that digest. -/
@[expose] def verifyAurmClaim (pin : Option Digest384) (bytes : ByteArray) : Option AurmGoal :=
  match pin with
  | none =>
    match decodeAurm bytes with
    | some b =>
      if verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) &&
          b.claimShape true then b.goal? else none
    | none => none
  | some p =>
    match decodeAurmWithFlags 1 bytes with
    | some b =>
      if digest384Eq (computeRulesDigest384 b.rules) p && verifyDecoded b bytes.size b.rules &&
          b.claimShape false then b.goal? else none
    | none => none

@[expose] def goalMatches (proved goal : AurmGoal) : Bool :=
  proved.maxTrust.le goal.maxTrust && digest384Eq proved.lhs goal.lhs &&
  digest384Eq proved.rhs goal.rhs && digest384Eq proved.env goal.env

/-- Accept a bundle only for the caller's goal: the three digests are the
caller's and the bundle's trust ceiling is at most the caller's. -/
@[expose] def verifyAurmGoalDigest (pin : Option Digest384) (goal : AurmGoal)
    (bytes : ByteArray) : Bool :=
  match verifyAurmClaim pin bytes with
  | some proved => goalMatches proved goal
  | none => false

/-! ## Handle equality across two arenas -/

mutual
  @[expose] def arenaHandlesFuel (nodes₁ nodes₂ : Array AurmCamNode) :
      Nat → Nat → Nat → Array (Option Nat) → Bool × Array (Option Nat)
    | 0, _, _, mate => (false, mate)
    | fuel + 1, x, y, mate =>
      if (decide (x < nodes₁.size) && decide (y < nodes₂.size)) = false then (false, mate)
      else
        match mate[x]? with
        | some (some y') => (y' == y, mate)
        | _ =>
          match nodes₁[x]?, nodes₂[y]? with
          | some a, some b =>
            if (camHead a == camHead b) = false then (false, mate)
            else
              match arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids a) (camKids b) mate with
              | (true, mate') => (true, setAt mate' x (some y))
              | (false, mate') => (false, mate')
          | _, _ => (false, mate)

  @[expose] def arenaHandlesKidsFuel (nodes₁ nodes₂ : Array AurmCamNode) (fuel parent₁ : Nat) :
      List (Nat × Nat) → List (Nat × Nat) → Array (Option Nat) → Bool × Array (Option Nat)
    | [], [], mate => (true, mate)
    | (_, c₁) :: as, (_, c₂) :: bs, mate =>
      if decide (c₁ < parent₁) = false then (false, mate)
      else
        match arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate with
        | (true, mate') => arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ as bs mate'
        | (false, mate') => (false, mate')
    | _, _, mate => (false, mate)
end

/-- Compare two handles across two (possibly differently numbered) wire arenas
in `O(|V₁| + |E₁|)` steps by memoizing each verified handle mate in `nodes₁`. -/
@[expose] def arenaHandlesEq (nodes₁ nodes₂ : Array AurmCamNode) (h₁ h₂ : Nat) : Bool :=
  (arenaHandlesFuel nodes₁ nodes₂ nodes₁.size h₁ h₂ (.replicate nodes₁.size none)).1

private theorem arenaHandlesFuel_zero (nodes₁ nodes₂ : Array AurmCamNode) (x y : Nat)
    (mate : Array (Option Nat)) :
    arenaHandlesFuel nodes₁ nodes₂ 0 x y mate = (false, mate) := by
  unfold arenaHandlesFuel; rfl

private theorem arenaHandlesKidsFuel_nil_nil (nodes₁ nodes₂ : Array AurmCamNode)
    (fuel parent₁ : Nat) (mate : Array (Option Nat)) :
    arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ [] [] mate = (true, mate) := by
  unfold arenaHandlesKidsFuel; rfl

private theorem arenaHandlesKidsFuel_nil_cons (nodes₁ nodes₂ : Array AurmCamNode)
    (fuel parent₁ : Nat) (e : Nat × Nat) (es : List (Nat × Nat)) (mate : Array (Option Nat)) :
    arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ [] (e :: es) mate = (false, mate) := by
  obtain ⟨_, _⟩ := e
  unfold arenaHandlesKidsFuel; rfl

private theorem arenaHandlesKidsFuel_cons_nil (nodes₁ nodes₂ : Array AurmCamNode)
    (fuel parent₁ : Nat) (e : Nat × Nat) (es : List (Nat × Nat)) (mate : Array (Option Nat)) :
    arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ (e :: es) [] mate = (false, mate) := by
  obtain ⟨_, _⟩ := e
  unfold arenaHandlesKidsFuel; rfl

private def HandlesMateOk (ts₁ ts₂ : Array ABT) (mate : Array (Option Nat)) : Prop :=
  ∀ (x y : Nat), mate[x]? = some (some y) → ∃ t, ts₁[x]? = some t ∧ ts₂[y]? = some t

private theorem arenaHandlesKids_sound {nodes₁ nodes₂ : Array AurmCamNode} {ts₁ ts₂ : Array ABT}
    {fuel parent₁ : Nat}
    (ih : ∀ c₁ c₂ mate, HandlesMateOk ts₁ ts₂ mate →
      HandlesMateOk ts₁ ts₂ (arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate).2 ∧
      ((arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate).1 = true →
        ∃ t, ts₁[c₁]? = some t ∧ ts₂[c₂]? = some t)) :
    ∀ (as bs : List (Nat × Nat)) (mate : Array (Option Nat)),
      HandlesMateOk ts₁ ts₂ mate →
      HandlesMateOk ts₁ ts₂ (arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ as bs mate).2 ∧
      ((arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ as bs mate).1 = true →
        as.map (fun e => ts₁[e.2]?) = bs.map (fun e => ts₂[e.2]?))
  | [], [], mate, inv => by
    rw [arenaHandlesKidsFuel_nil_nil]; exact ⟨inv, fun _ => rfl⟩
  | (_, c₁) :: as, (_, c₂) :: bs, mate, inv => by
    simp only [arenaHandlesKidsFuel]
    split
    · exact ⟨inv, fun h => by simp at h⟩
    · have h1 := ih c₁ c₂ mate inv
      revert h1
      cases arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate with
      | mk ok1 mate1 =>
        intro h1
        cases ok1 with
        | false => exact ⟨h1.1, fun h => by simp at h⟩
        | true =>
          obtain ⟨t, ht₁, ht₂⟩ := h1.2 rfl
          obtain ⟨inv2, hrest⟩ := arenaHandlesKids_sound ih as bs mate1 h1.1
          exact ⟨inv2, fun h => by simp only [List.map_cons, ht₁, ht₂, hrest h]⟩
  | [], _ :: _, mate, inv => by
    rw [arenaHandlesKidsFuel_nil_cons]; exact ⟨inv, fun h => by simp at h⟩
  | _ :: _, [], mate, inv => by
    rw [arenaHandlesKidsFuel_cons_nil]; exact ⟨inv, fun h => by simp at h⟩

private theorem arenaHandlesFuel_sound {nodes₁ nodes₂ : Array AurmCamNode} {ts₁ ts₂ : Array ABT}
    (rb₁ : Readback nodes₁ ts₁) (fits₁ : ∀ nd ∈ nodes₁, camFits nd = true)
    (rb₂ : Readback nodes₂ ts₂) (fits₂ : ∀ nd ∈ nodes₂, camFits nd = true) :
    ∀ (fuel x y : Nat) (mate : Array (Option Nat)), HandlesMateOk ts₁ ts₂ mate →
      HandlesMateOk ts₁ ts₂ (arenaHandlesFuel nodes₁ nodes₂ fuel x y mate).2 ∧
      ((arenaHandlesFuel nodes₁ nodes₂ fuel x y mate).1 = true →
        ∃ t, ts₁[x]? = some t ∧ ts₂[y]? = some t)
  | 0, x, y, mate, inv => by
    rw [arenaHandlesFuel_zero]; exact ⟨inv, fun h => by simp at h⟩
  | fuel + 1, x, y, mate, inv => by
    have checkNodes : ∀ (mate₀ : Array (Option Nat)), HandlesMateOk ts₁ ts₂ mate₀ →
        HandlesMateOk ts₁ ts₂
          (match nodes₁[x]?, nodes₂[y]? with
           | some a, some b =>
             if (camHead a == camHead b) = false then (false, mate₀)
             else
               match arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids a) (camKids b) mate₀ with
               | (true, mate') => (true, setAt mate' x (some y))
               | (false, mate') => (false, mate')
           | _, _ => (false, mate₀)).2 ∧
        ((match nodes₁[x]?, nodes₂[y]? with
          | some a, some b =>
            if (camHead a == camHead b) = false then (false, mate₀)
            else
              match arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids a) (camKids b) mate₀ with
              | (true, mate') => (true, setAt mate' x (some y))
              | (false, mate') => (false, mate')
          | _, _ => (false, mate₀)).1 = true →
          ∃ t, ts₁[x]? = some t ∧ ts₂[y]? = some t) := by
      intro mate₀ inv₀
      cases hx : nodes₁[x]? with
      | none => exact ⟨inv₀, fun h => by simp at h⟩
      | some a =>
        cases hy : nodes₂[y]? with
        | none => exact ⟨inv₀, fun h => by simp at h⟩
        | some b =>
          dsimp only
          split
          · exact ⟨inv₀, fun h => by simp at h⟩
          · rename_i hheadNotFalse
            have hhead : camHead a = camHead b :=
              beq_iff_eq.mp (Bool.not_eq_false _ ▸ hheadNotFalse)
            have hk := arenaHandlesKids_sound (parent₁ := x)
              (fun c₁ c₂ m im => arenaHandlesFuel_sound rb₁ fits₁ rb₂ fits₂ fuel c₁ c₂ m im)
              (camKids a) (camKids b) mate₀ inv₀
            revert hk
            cases arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids a) (camKids b) mate₀ with
            | mk okK mate' =>
              intro hk
              cases okK with
              | false => exact ⟨hk.1, fun h => by simp at h⟩
              | true =>
                obtain ⟨s, hs, hn₁, _⟩ := rb₁.node x a hx
                obtain ⟨t, ht, hn₂, _⟩ := rb₂.node y b hy
                have fa : camFits a = true :=
                  fits₁ a (Array.mem_iff_getElem?.mpr ⟨x, hx⟩)
                have fb : camFits b = true :=
                  fits₂ b (Array.mem_iff_getElem?.mpr ⟨y, hy⟩)
                have fitsIdx₁ : ∀ (i : Nat) (nd' : AurmCamNode), nodes₁[i]? = some nd' → camFits nd' = true :=
                  fun i nd' hi => fits₁ nd' (Array.mem_iff_getElem?.mpr ⟨i, hi⟩)
                have fitsIdx₂ : ∀ (i : Nat) (nd' : AurmCamNode), nodes₂[i]? = some nd' → camFits nd' = true :=
                  fun i nd' hi => fits₂ nd' (Array.mem_iff_getElem?.mpr ⟨i, hi⟩)
                obtain ⟨hh₁, hk₁⟩ := hn₁.termHead fa
                  (fun e _ key K big => rb₁.no_marker fitsIdx₁ e.2 key K big)
                obtain ⟨hh₂, hk₂⟩ := hn₂.termHead fb
                  (fun e _ key K big => rb₂.no_marker fitsIdx₂ e.2 key K big)
                have sameKids : hashedKids s = hashedKids t :=
                  (List.map_inj_right fun _ _ h => Option.some.inj h).mp
                    (hk₁.symm.trans ((hk.2 rfl).trans hk₂))
                have sameTerm : s = t := termHead?_inj (hhead ▸ hh₁) hh₂ sameKids
                subst sameTerm
                refine ⟨?_, fun _ => ⟨s, hs, ht⟩⟩
                intro x' y' hm
                rcases getElem?_setAt _ _ _ _ _ hm with ⟨rfl, e⟩ | old
                · cases e
                  exact ⟨s, hs, ht⟩
                · exact hk.1 x' y' old
    simp only [arenaHandlesFuel]
    split
    · exact ⟨inv, fun h => by simp at h⟩
    · cases hmx : mate[x]? with
      | none => exact checkNodes mate inv
      | some opt =>
        cases opt with
        | none => exact checkNodes mate inv
        | some y' =>
          refine ⟨inv, fun hyy => ?_⟩
          rw [← beq_iff_eq.mp hyy]
          exact inv x y' hmx

private theorem arenaHandlesKids_complete {nodes₁ nodes₂ : Array AurmCamNode} {ts₁ ts₂ : Array ABT}
    {fuel parent₁ : Nat}
    (ihSound : ∀ c₁ c₂ mate, HandlesMateOk ts₁ ts₂ mate →
      HandlesMateOk ts₁ ts₂ (arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate).2)
    (ihComp : ∀ c₁ c₂ t mate, HandlesMateOk ts₁ ts₂ mate → c₁ < parent₁ →
      ts₁[c₁]? = some t → ts₂[c₂]? = some t →
      (arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate).1 = true) :
    ∀ (as bs : List (Nat × Nat)) (ks : List ABT) (mate : Array (Option Nat)),
      HandlesMateOk ts₁ ts₂ mate →
      (∀ e ∈ as, e.2 < parent₁) →
      as.map (fun e => ts₁[e.2]?) = ks.map some →
      bs.map (fun e => ts₂[e.2]?) = ks.map some →
      (arenaHandlesKidsFuel nodes₁ nodes₂ fuel parent₁ as bs mate).1 = true
  | [], [], [], mate, _, _, _, _ => by rw [arenaHandlesKidsFuel_nil_nil]
  | e₁ :: as, e₂ :: bs, child :: ks, mate, inv, hlt, hm₁, hm₂ => by
    obtain ⟨b₁, c₁⟩ := e₁
    obtain ⟨b₂, c₂⟩ := e₂
    simp only [List.map_cons, List.cons.injEq] at hm₁ hm₂
    have cLt : c₁ < parent₁ := hlt (b₁, c₁) List.mem_cons_self
    have hok := ihComp c₁ c₂ child mate inv cLt hm₁.1 hm₂.1
    have hinv1 := ihSound c₁ c₂ mate inv
    simp only [arenaHandlesKidsFuel, decide_eq_true cLt, Bool.false_eq_true, ↓reduceIte]
    revert hok hinv1
    cases arenaHandlesFuel nodes₁ nodes₂ fuel c₁ c₂ mate with
    | mk ok1 mate1 =>
      intro hok hinv1
      subst hok
      exact arenaHandlesKids_complete ihSound ihComp as bs ks mate1 hinv1
        (fun e' he' => hlt e' (List.mem_cons_of_mem _ he')) hm₁.2 hm₂.2
  | [], _ :: _, [], _, _, _, _, hm₂ => by simp at hm₂
  | [], _, _ :: _, _, _, _, hm₁, _ => by simp at hm₁
  | _ :: _, [], [], _, _, _, hm₁, _ => by simp at hm₁
  | _ :: _, [], _ :: _, _, _, _, _, hm₂ => by simp at hm₂
  | _ :: _, _ :: _, [], _, _, _, hm₁, _ => by simp at hm₁

private theorem arenaHandlesFuel_complete {nodes₁ nodes₂ : Array AurmCamNode} {ts₁ ts₂ : Array ABT}
    (rb₁ : Readback nodes₁ ts₁) (fits₁ : ∀ nd ∈ nodes₁, camFits nd = true)
    (rb₂ : Readback nodes₂ ts₂) (fits₂ : ∀ nd ∈ nodes₂, camFits nd = true)
    (inj₂ : ∀ (j₁ j₂ : Nat) (t : ABT), ts₂[j₁]? = some t → ts₂[j₂]? = some t → j₁ = j₂) :
    ∀ (fuel x y : Nat) (t : ABT) (mate : Array (Option Nat)),
      HandlesMateOk ts₁ ts₂ mate → x < fuel →
      ts₁[x]? = some t → ts₂[y]? = some t →
      (arenaHandlesFuel nodes₁ nodes₂ fuel x y mate).1 = true
  | 0, x, _, _, _, _, lt, _, _ => absurd lt (Nat.not_lt_zero x)
  | fuel + 1, x, y, t, mate, inv, lt, hxTs, hyTs => by
    obtain ⟨xl, _⟩ := Array.getElem?_eq_some_iff.mp hxTs
    obtain ⟨yl, _⟩ := Array.getElem?_eq_some_iff.mp hyTs
    have xLt : x < nodes₁.size := rb₁.size ▸ xl
    have yLt : y < nodes₂.size := rb₂.size ▸ yl
    have hx : nodes₁[x]? = some nodes₁[x] := Array.getElem?_eq_getElem xLt
    have hy : nodes₂[y]? = some nodes₂[y] := Array.getElem?_eq_getElem yLt
    obtain ⟨t₁, ht₁, hn₁, hback₁⟩ := rb₁.node x nodes₁[x] hx
    obtain ⟨t₂, ht₂, hn₂, _⟩ := rb₂.node y nodes₂[y] hy
    cases Option.some.inj (ht₁.symm.trans hxTs)
    cases Option.some.inj (ht₂.symm.trans hyTs)
    have fa : camFits nodes₁[x] = true := fits₁ nodes₁[x] (Array.getElem_mem xLt)
    have fb : camFits nodes₂[y] = true := fits₂ nodes₂[y] (Array.getElem_mem yLt)
    have fitsIdx₁ : ∀ (i : Nat) (nd' : AurmCamNode), nodes₁[i]? = some nd' → camFits nd' = true :=
      fun i nd' hi => fits₁ nd' (Array.mem_iff_getElem?.mpr ⟨i, hi⟩)
    have fitsIdx₂ : ∀ (i : Nat) (nd' : AurmCamNode), nodes₂[i]? = some nd' → camFits nd' = true :=
      fun i nd' hi => fits₂ nd' (Array.mem_iff_getElem?.mpr ⟨i, hi⟩)
    obtain ⟨hh₁, hk₁⟩ := hn₁.termHead fa (fun e _ key K big => rb₁.no_marker fitsIdx₁ e.2 key K big)
    obtain ⟨hh₂, hk₂⟩ := hn₂.termHead fb (fun e _ key K big => rb₂.no_marker fitsIdx₂ e.2 key K big)
    have sameHeadEq : (camHead nodes₁[x] == camHead nodes₂[y]) = true :=
      beq_iff_eq.mpr (Option.some.inj (hh₁.symm.trans hh₂))
    have runBody : (match nodes₁[x]?, nodes₂[y]? with
        | some a, some b =>
          if (camHead a == camHead b) = false then (false, mate)
          else
            match arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids a) (camKids b) mate with
            | (true, mate') => (true, setAt mate' x (some y))
            | (false, mate') => (false, mate')
        | _, _ => (false, mate)).1 = true := by
      simp only [hx, hy, sameHeadEq, Bool.true_eq_false, ↓reduceIte]
      have hkOk := arenaHandlesKids_complete
        (fun c₁ c₂ m im => (arenaHandlesFuel_sound rb₁ fits₁ rb₂ fits₂ fuel c₁ c₂ m im).1)
        (fun c₁ c₂ child m im hc h1 h2 =>
          arenaHandlesFuel_complete rb₁ fits₁ rb₂ fits₂ inj₂ fuel c₁ c₂ child m im
            (Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ lt)) h1 h2)
        (camKids nodes₁[x]) (camKids nodes₂[y]) (hashedKids t) mate inv hback₁ hk₁ hk₂
      revert hkOk
      cases arenaHandlesKidsFuel nodes₁ nodes₂ fuel x (camKids nodes₁[x]) (camKids nodes₂[y]) mate with
      | mk okK mate' =>
        intro hkOk
        subst hkOk
        rfl
    simp only [arenaHandlesFuel, decide_eq_true xLt, decide_eq_true yLt, Bool.and_self,
      Bool.true_eq_false, ↓reduceIte]
    cases hmx : mate[x]? with
    | none => exact runBody
    | some opt =>
      cases opt with
      | none => exact runBody
      | some y' =>
        obtain ⟨t', ht₁', ht₂'⟩ := inv x y' hmx
        cases Option.some.inj (ht₁'.symm.trans hxTs)
        exact beq_iff_eq.mpr (inj₂ y' y t ht₂' hyTs)

theorem arenaHandlesEq_iff {nodes₁ nodes₂ : Array AurmCamNode} {a₁ a₂ : CamArena}
    (ha₁ : toCamArena? nodes₁ = some a₁) (ha₂ : toCamArena? nodes₂ = some a₂)
    (h₁ h₂ : Nat) :
    arenaHandlesEq nodes₁ nodes₂ h₁ h₂ = true ↔
      ∃ t, arenaGet? a₁ h₁ = some t ∧ arenaGet? a₂ h₂ = some t := by
  obtain ⟨ts₁, rb₁, _, hget₁⟩ := toCamArena?_readback ha₁
  obtain ⟨ts₂, rb₂, _, hget₂⟩ := toCamArena?_readback ha₂
  have fits₁ := toCamArena?_fits ha₁
  have fits₂ := toCamArena?_fits ha₂
  have inj₂ : ∀ (j₁ j₂ : Nat) (t : ABT), ts₂[j₁]? = some t → ts₂[j₂]? = some t → j₁ = j₂ :=
    rb₂.injective
      (fun k nd hk => fits₂ nd (Array.mem_iff_getElem?.mpr ⟨k, hk⟩))
      (fun _ _ _ hi hj => toCamArena?_distinct ha₂ hi hj)
  have baseInv : HandlesMateOk ts₁ ts₂ (.replicate nodes₁.size none) := by
    intro x y h
    rw [Array.getElem?_replicate] at h
    split at h <;> cases h
  simp only [arenaHandlesEq, hget₁, hget₂]
  constructor
  · exact (arenaHandlesFuel_sound rb₁ fits₁ rb₂ fits₂ nodes₁.size h₁ h₂ _ baseInv).2
  · rintro ⟨t, ht₁, ht₂⟩
    obtain ⟨ltTs, _⟩ := Array.getElem?_eq_some_iff.mp ht₁
    exact arenaHandlesFuel_complete rb₁ fits₁ rb₂ fits₂ inj₂ nodes₁.size h₁ h₂ t _ baseInv
      (rb₁.size ▸ ltTs) ht₁ ht₂

/-- Compare two `CamHandle` endpoints across two `HomoiconicArena`s without
expanding shared DAGs into trees. -/
@[expose] def camHandlesEq (src dst : HomoiconicArena) (h₁ h₂ : CamHandle) : Bool :=
  arenaHandlesEq src.nodes dst.nodes h₁.toNat h₂.toNat

/-- One definition in a caller-owned arena, naming its body by `CamHandle`. -/
structure GoalHandleDef where
  symId : Nat
  envSealed : Bool
  unfoldAllowed : Bool
  body : CamHandle
  deriving DecidableEq, Repr

@[expose] def arenaHandlesDefsList (bundleNodes srcNodes : Array AurmCamNode) :
    List AurmEnvEntry → List GoalHandleDef → Bool
  | [], [] => true
  | e :: es, g :: gs =>
    (e.symId == g.symId) && (e.envSealed == g.envSealed) &&
    (e.unfoldAllowed == g.unfoldAllowed) &&
    arenaHandlesEq bundleNodes srcNodes e.bodyH g.body.toNat &&
    arenaHandlesDefsList bundleNodes srcNodes es gs
  | _, _ => false

/-- Check a bundle's statement directly against handles in a caller-owned
`HomoiconicArena` (even when the bundle and caller use independent handle
numberings). Each endpoint and each definition body is compared by
`arenaHandlesEq`, so shared sub-DAGs are not expanded into trees. -/
@[expose] def verifyAurmGoalHandles (src : HomoiconicArena) (defs : List GoalHandleDef)
    (lhsH rhsH : CamHandle) (maxTrust : ExecModel) (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b =>
    isCamArenaNodes src.nodes &&
    verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) &&
    b.claimShape true && b.maxTrust.le maxTrust &&
    isCamArenaNodes b.camNodes &&
    arenaHandlesEq b.camNodes src.nodes b.targetConvLhsH lhsH.toNat &&
    arenaHandlesEq b.camNodes src.nodes b.targetConvRhsH rhsH.toNat &&
    arenaHandlesDefsList b.camNodes src.nodes b.envEntries.toList defs

/-- The caller's own terms and definitions, compared with what the bundle reads
back as. Built-in rules. No digest is involved. -/
@[expose] def verifyAurmGoalTerms (defs : List GoalDef) (lhs rhs : ABT) (maxTrust : ExecModel)
    (bytes : ByteArray) : Bool :=
  match decodeAurm bytes with
  | none => false
  | some b =>
    verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) &&
    b.claimShape true && b.maxTrust.le maxTrust &&
    match toCamArena? b.camNodes with
    | none => false
    | some a =>
      letI : DecidableEq ABT := readbackEq
      decide (arenaGet? a b.targetConvLhsH = some lhs ∧
        arenaGet? a b.targetConvRhsH = some rhs ∧ DefsAt (arenaGet? a) b.envEntries defs)

/-! ## What a bundle's statement reads back as -/

/-- The statement of a bundle read back from its own arena: the two target
terms and the definitions, in the order of the file. -/
structure ReadsAs (b : AurmBundle) (a : CamArena) (lhs rhs : ABT) (defs : List GoalDef) :
    Prop where
  arena : toCamArena? b.camNodes = some a
  left : arenaGet? a b.targetConvLhsH = some lhs
  right : arenaGet? a b.targetConvRhsH = some rhs
  defs : DefsAt (arenaGet? a) b.envEntries defs

theorem ReadsAs.env {b : AurmBundle} {a : CamArena} {lhs rhs : ABT} {defs : List GoalDef}
    (h : ReadsAs b a lhs rhs defs) :
    b.toGlobalEnv = defsEnv defs ∧ b.toUnfoldSet = defsUnfold defs :=
  toGlobalEnv_defs h.arena h.defs

theorem ReadsAs.symbols {b : AurmBundle} {a : CamArena} {lhs rhs : ABT} {defs : List GoalDef}
    (h : ReadsAs b a lhs rhs defs) :
    defs.map (·.symId) = b.envEntries.toList.map (·.symId) := by
  have m := congrArg (List.map Prod.fst) h.defs
  simp only [List.map_map] at m
  exact m.symm

/-- The digests of a decoded bundle's statement are the digests of what it
reads back as. -/
theorem ReadsAs.digests {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (hd : decodeAurmWithFlags flags bs = some b) {a : CamArena} {lhs rhs : ABT}
    {defs : List GoalDef} (h : ReadsAs b a lhs rhs defs) :
    (termDigests b.camNodes)[b.targetConvLhsH]? = abtDigest lhs ∧
    (termDigests b.camNodes)[b.targetConvRhsH]? = abtDigest rhs ∧
    defsDigest defs = some (envDigest b.camNodes b.envEntries) := by
  obtain ⟨_, envOk, _⟩ := decodeAurm_wire hd
  have fits := toCamArena?_fits h.arena
  obtain ⟨ts, rb, _, hget⟩ := toCamArena?_readback h.arena
  obtain ⟨dl, hl, al⟩ := termDigests_at rb fits ((hget _).symm.trans h.left)
  obtain ⟨dr, hr, ar⟩ := termDigests_at rb fits ((hget _).symm.trans h.right)
  refine ⟨hl.trans al.symm, hr.trans ar.symm, ?_⟩
  have look : arenaGet? a = fun i => ts[i]? := funext hget
  exact envDigest_spec rb fits (look ▸ h.defs)
    (fun e he => (envOk e (Array.mem_toList_iff.mp he)).1)

/-- A decoded bundle whose conversion tape replays has a statement to read back. -/
theorem readsAs_of_replay {flags : UInt8} {bs : ByteArray} {b : AurmBundle}
    (hd : decodeAurmWithFlags flags bs = some b)
    (hc : checkAurmConvTape b = some (b.targetConvLhsH, b.targetConvRhsH)) :
    ∃ (a : CamArena) (lhs rhs : ABT) (defs : List GoalDef), ReadsAs b a lhs rhs defs ∧
      ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs := by
  obtain ⟨_, envOk, _⟩ := decodeAurm_wire hd
  obtain ⟨a, ha, size, lhs, rhs, hl, hr, rel⟩ := checkAurmConvTape_sound b hc
  have body : ∀ e ∈ b.envEntries.toList, ∃ t, arenaGet? a e.bodyH = some t := by
    intro e he
    have lt : e.bodyH < a.size := size ▸ (envOk e (Array.mem_toList_iff.mp he)).2
    exact ⟨a.nodeAt ⟨e.bodyH, lt⟩, by unfold arenaGet?; simp only [lt, ↓reduceDIte]⟩
  refine ⟨a, lhs, rhs,
    b.envEntries.toList.map (fun e =>
      ⟨e.symId, e.envSealed, e.unfoldAllowed, (arenaGet? a e.bodyH).getD (.bvar 0)⟩),
    ⟨ha, hl, hr, ?_⟩, rel⟩
  unfold DefsAt
  rw [List.map_map]
  apply List.map_congr_left
  intro e he
  obtain ⟨t, ht⟩ := body e he
  simp only [Function.comp_apply, ht, Option.getD_some]

theorem AurmBundle.goal?_some {b : AurmBundle} {g : AurmGoal} (h : b.goal? = some g) :
    (termDigests b.camNodes)[b.targetConvLhsH]? = some g.lhs ∧
    (termDigests b.camNodes)[b.targetConvRhsH]? = some g.rhs ∧
    g.env = envDigest b.camNodes b.envEntries ∧ g.maxTrust = b.maxTrust := by
  unfold AurmBundle.goal? at h
  dsimp only at h
  split at h
  · rename_i l r hl hr
    cases h
    exact ⟨hl, hr, rfl, rfl⟩
  · cases h

/-! ## Soundness of the claim -/

/-- An accepted claim, read back. The bundle decodes under the flag its mode
requires, its conversion tape replays, its statement reads back as terms and
definitions whose digests are the reported ones, the two terms are
convertible under those definitions, and the derivation tape checks. -/
theorem verifyAurmClaim_sound {pin : Option Digest384} {bytes : ByteArray} {proved : AurmGoal}
    (ok : verifyAurmClaim pin bytes = some proved) :
    ∃ (b : AurmBundle) (a : CamArena) (lhs rhs : ABT) (defs : List GoalDef),
      decodeAurmWithFlags (if pin.isSome then 1 else 0) bytes = some b ∧
      ReadsAs b a lhs rhs defs ∧
      abtDigest lhs = some proved.lhs ∧ abtDigest rhs = some proved.rhs ∧
      defsDigest defs = some proved.env ∧ proved.maxTrust = b.maxTrust ∧
      ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs ∧
      symbolsIncrease (defs.map (·.symId)) = true ∧
      checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
        some b.targetConclH ∧
      (pin = none → b.rules = trustedKernelRules b.targetConvLhsH b.targetConvRhsH ∧
        groundArenaDecode b.groundArena b.targetConclH =
          some (convEq b.targetConvLhsH b.targetConvRhsH)) ∧
      (∀ p, pin = some p → computeRulesDigest384 b.rules = p) := by
  cases pin with
  | none =>
    simp only [verifyAurmClaim] at ok
    cases hd : decodeAurm bytes with
    | none => rw [hd] at ok; cases ok
    | some b =>
      rw [hd] at ok
      dsimp only at ok
      split at ok
      · rename_i c
        simp only [verifyDecoded, AurmBundle.claimShape, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, Bool.not_true, Bool.false_or] at c
        obtain ⟨⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩, hc⟩, hr⟩, sorted, concl⟩ := c
        obtain ⟨a, lhs, rhs, defs, reads, rel⟩ := readsAs_of_replay hd hc
        obtain ⟨dl, dr, de⟩ := reads.digests hd
        obtain ⟨gl, gr, ge, gt⟩ := AurmBundle.goal?_some ok
        have pinned := eq_of_ruleTableEq hp
        exact ⟨b, a, lhs, rhs, defs, hd, reads, dl.symm.trans gl, dr.symm.trans gr,
          ge ▸ de, gt, rel, reads.symbols ▸ sorted, pinned ▸ hr, fun _ => ⟨pinned, concl⟩,
          fun _ h => (by cases h)⟩
      · cases ok
  | some p =>
    simp only [verifyAurmClaim] at ok
    cases hd : decodeAurmWithFlags 1 bytes with
    | none => rw [hd] at ok; cases ok
    | some b =>
      rw [hd] at ok
      dsimp only at ok
      split at ok
      · rename_i c
        simp only [verifyDecoded, AurmBundle.claimShape, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq, digest384Eq_eq_true_iff, Bool.not_false, Bool.true_or, and_true] at c
        obtain ⟨⟨hpin, ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hc⟩, hr⟩, sorted⟩ := c
        obtain ⟨a, lhs, rhs, defs, reads, rel⟩ := readsAs_of_replay hd hc
        obtain ⟨dl, dr, de⟩ := reads.digests hd
        obtain ⟨gl, gr, ge, gt⟩ := AurmBundle.goal?_some ok
        exact ⟨b, a, lhs, rhs, defs, hd, reads, dl.symm.trans gl, dr.symm.trans gr,
          ge ▸ de, gt, rel, reads.symbols ▸ sorted, hr, fun h => (by cases h),
          fun _ h => hpin.trans (Option.some.inj h)⟩
      · cases ok

theorem verifyAurmGoalDigest_iff {pin : Option Digest384} {goal : AurmGoal} {bytes : ByteArray} :
    verifyAurmGoalDigest pin goal bytes = true ↔
      ∃ proved, verifyAurmClaim pin bytes = some proved ∧
        proved.maxTrust.le goal.maxTrust = true ∧ proved.lhs = goal.lhs ∧
        proved.rhs = goal.rhs ∧ proved.env = goal.env := by
  unfold verifyAurmGoalDigest
  cases verifyAurmClaim pin bytes with
  | none => simp
  | some proved =>
    simp only [goalMatches, Bool.and_eq_true, digest384Eq_eq_true_iff, Option.some.injEq,
      exists_eq_left', and_assoc]

/-- What acceptance of a digest goal gives. The bundle's two target handles
read back as terms whose digests are the goal's, those terms are convertible
under the bundle's own environment and unfolding policy, that environment is
the one its definitions denote and their digest is the goal's, and the
bundle's trust ceiling is within the goal's. With the built-in rules the
derivation concludes the conversion fact for that pair. -/
theorem verifyAurmGoalDigest_sound {pin : Option Digest384} {goal : AurmGoal} {bytes : ByteArray}
    (ok : verifyAurmGoalDigest pin goal bytes = true) :
    ∃ (b : AurmBundle) (a : CamArena) (lhs rhs : ABT) (defs : List GoalDef),
      decodeAurmWithFlags (if pin.isSome then 1 else 0) bytes = some b ∧
      ReadsAs b a lhs rhs defs ∧
      abtDigest lhs = some goal.lhs ∧ abtDigest rhs = some goal.rhs ∧
      defsDigest defs = some goal.env ∧ b.maxTrust.le goal.maxTrust = true ∧
      ConvRel b.toGlobalEnv b.toUnfoldSet lhs rhs ∧
      symbolsIncrease (defs.map (·.symId)) = true ∧
      checkArenaDerivTape b.groundArena b.rules b.maxTrust b.lobBudget b.derivSteps =
        some b.targetConclH ∧
      (pin = none → b.rules = trustedKernelRules b.targetConvLhsH b.targetConvRhsH ∧
        groundArenaDecode b.groundArena b.targetConclH =
          some (convEq b.targetConvLhsH b.targetConvRhsH)) ∧
      (∀ p, pin = some p → computeRulesDigest384 b.rules = p) := by
  obtain ⟨proved, claim, trust, el, er, ee⟩ := verifyAurmGoalDigest_iff.mp ok
  obtain ⟨b, a, lhs, rhs, defs, hd, reads, dl, dr, de, dt, rel, sorted, tape, rules⟩ :=
    verifyAurmClaim_sound claim
  exact ⟨b, a, lhs, rhs, defs, hd, reads, el ▸ dl, er ▸ dr, ee ▸ de, dt ▸ trust, rel, sorted,
    tape, rules⟩

/-- For a caller who computed the goal's three digests from two terms and a
list of definitions in hand. Acceptance gives the conversion between those
terms under those definitions. Otherwise the bundle's own statement differs
from the caller's, and then two different byte strings, one hashed for the
bundle's statement and one for the caller's, have the same Keccak-384 value. -/
theorem verifyAurmGoalDigest_for {pin : Option Digest384} {goal : AurmGoal} {bytes : ByteArray}
    (ok : verifyAurmGoalDigest pin goal bytes = true) {lhs₀ rhs₀ : ABT} {defs₀ : List GoalDef}
    (hl : abtDigest lhs₀ = some goal.lhs) (hr : abtDigest rhs₀ = some goal.rhs)
    (he : defsDigest defs₀ = some goal.env) :
    ConvRel (defsEnv defs₀) (defsUnfold defs₀) lhs₀ rhs₀ ∨
    ∃ (b : AurmBundle) (a : CamArena) (lhs rhs : ABT) (defs : List GoalDef),
      decodeAurmWithFlags (if pin.isSome then 1 else 0) bytes = some b ∧
      ReadsAs b a lhs rhs defs ∧
      (TermClash lhs lhs₀ ∨ TermClash rhs rhs₀ ∨ DefsClash defs defs₀) := by
  obtain ⟨b, a, lhs, rhs, defs, hd, reads, dl, dr, de, _, rel, _⟩ := verifyAurmGoalDigest_sound ok
  rcases abtDigest_inj dl hl with sameL | clash
  · rcases abtDigest_inj dr hr with sameR | clash
    · rcases defsDigest_inj de he with sameE | clash
      · subst sameL sameR sameE
        rw [reads.env.1, reads.env.2] at rel
        exact .inl rel
      · exact .inr ⟨b, a, lhs, rhs, defs, hd, reads, .inr (.inr clash)⟩
    · exact .inr ⟨b, a, lhs, rhs, defs, hd, reads, .inr (.inl clash)⟩
  · exact .inr ⟨b, a, lhs, rhs, defs, hd, reads, .inl clash⟩

/-! ## The term form -/

private theorem verifyAurmGoalTerms_parts {defs : List GoalDef} {lhs rhs : ABT} {m : ExecModel}
    {bytes : ByteArray} (ok : verifyAurmGoalTerms defs lhs rhs m bytes = true) :
    ∃ (b : AurmBundle) (a : CamArena), decodeAurm bytes = some b ∧
      verifyDecoded b bytes.size (trustedKernelRules b.targetConvLhsH b.targetConvRhsH) = true ∧
      b.claimShape true = true ∧ b.maxTrust.le m = true ∧ ReadsAs b a lhs rhs defs := by
  unfold verifyAurmGoalTerms at ok
  cases hd : decodeAurm bytes with
  | none => rw [hd] at ok; cases ok
  | some b =>
    rw [hd] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨v, shape⟩, trust⟩, reads⟩ := ok
    cases ha : toCamArena? b.camNodes with
    | none => rw [ha] at reads; cases reads
    | some a =>
      rw [ha] at reads
      obtain ⟨l, r, d⟩ := of_decide_eq_true reads
      exact ⟨b, a, rfl, v, shape, trust, ha, l, r, d⟩

/-- The term form is sound outright: the caller's two terms are convertible
under the caller's definitions. -/
theorem verifyAurmGoalTerms_sound {defs : List GoalDef} {lhs rhs : ABT} {m : ExecModel}
    {bytes : ByteArray} (ok : verifyAurmGoalTerms defs lhs rhs m bytes = true) :
    ConvRel (defsEnv defs) (defsUnfold defs) lhs rhs ∧ verifyAurmBundle bytes = true ∧
    ∃ b : AurmBundle, decodeAurm bytes = some b ∧ b.maxTrust.le m = true ∧
      symbolsIncrease (defs.map (·.symId)) = true ∧
      groundArenaDecode b.groundArena b.targetConclH =
        some (convEq b.targetConvLhsH b.targetConvRhsH) := by
  obtain ⟨b, a, hd, v, shape, trust, reads⟩ := verifyAurmGoalTerms_parts ok
  have raw : verifyAurmBundle bytes = true := by
    unfold verifyAurmBundle
    rw [hd]
    exact v
  simp only [AurmBundle.claimShape, Bool.and_eq_true, decide_eq_true_eq, Bool.not_true,
    Bool.false_or] at shape
  have hc : checkAurmConvTape b = some (b.targetConvLhsH, b.targetConvRhsH) := by
    simp only [verifyDecoded, Bool.and_eq_true, beq_iff_eq] at v
    exact v.1.2
  obtain ⟨a', ha', _, x, y, hx, hy, rel⟩ := checkAurmConvTape_sound b hc
  cases Option.some.inj (ha'.symm.trans reads.arena)
  cases Option.some.inj (hx.symm.trans reads.left)
  cases Option.some.inj (hy.symm.trans reads.right)
  rw [reads.env.1, reads.env.2] at rel
  exact ⟨rel, raw, b, hd, trust, reads.symbols ▸ shape.1, shape.2⟩

/-- Whatever the term form accepts, the digest form accepts for the digests
of the same terms and definitions. -/
theorem verifyAurmGoalTerms_digest {defs : List GoalDef} {lhs rhs : ABT} {m : ExecModel}
    {bytes : ByteArray} (ok : verifyAurmGoalTerms defs lhs rhs m bytes = true) :
    ∃ l r e, abtDigest lhs = some l ∧ abtDigest rhs = some r ∧ defsDigest defs = some e ∧
      verifyAurmGoalDigest none ⟨l, r, e, m⟩ bytes = true := by
  obtain ⟨b, a, hd, v, shape, trust, reads⟩ := verifyAurmGoalTerms_parts ok
  obtain ⟨dl, dr, de⟩ := reads.digests hd
  have fits := toCamArena?_fits reads.arena
  obtain ⟨ts, rb, _, hget⟩ := toCamArena?_readback reads.arena
  obtain ⟨l, hl, al⟩ := termDigests_at rb fits ((hget _).symm.trans reads.left)
  obtain ⟨r, hr, ar⟩ := termDigests_at rb fits ((hget _).symm.trans reads.right)
  refine ⟨l, r, envDigest b.camNodes b.envEntries, al, ar, de, ?_⟩
  have goal : b.goal? = some ⟨l, r, envDigest b.camNodes b.envEntries, b.maxTrust⟩ := by
    unfold AurmBundle.goal?
    simp only [hl, hr]
    rfl
  apply verifyAurmGoalDigest_iff.mpr
  refine ⟨⟨l, r, envDigest b.camNodes b.envEntries, b.maxTrust⟩, ?_, trust, rfl, rfl, rfl⟩
  simp only [verifyAurmClaim, hd, v, shape, Bool.and_self, ↓reduceIte, goal]

private theorem arenaHandlesDefsList_iff {bundleNodes srcNodes : Array AurmCamNode}
    {aB aS : CamArena} (haB : toCamArena? bundleNodes = some aB)
    (haS : toCamArena? srcNodes = some aS) :
    ∀ (es : List AurmEnvEntry) (hdefs : List GoalHandleDef) (tdefs : List GoalDef),
      hdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, arenaGet? aS g.body.toNat)) =
        tdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)) →
      (arenaHandlesDefsList bundleNodes srcNodes es hdefs = true ↔
        es.map (fun e => (e.symId, e.envSealed, e.unfoldAllowed, arenaGet? aB e.bodyH)) =
          tdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)))
  | [], [], [], _ => by simp [arenaHandlesDefsList]
  | [], [], _ :: _, hm => by simp at hm
  | [], _ :: _, [], hm => by simp at hm
  | [], _ :: _, _ :: _, hm => by simp [arenaHandlesDefsList]
  | _ :: _, [], [], _ => by simp [arenaHandlesDefsList]
  | _ :: _, [], _ :: _, hm => by simp at hm
  | _ :: _, _ :: _, [], hm => by simp at hm
  | e :: es, hg :: hgs, tg :: tgs, hm => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨hi, hs, hu, hbody⟩, hrest⟩ := hm
    simp only [arenaHandlesDefsList, Bool.and_eq_true, beq_iff_eq,
      arenaHandlesEq_iff haB haS e.bodyH hg.body.toNat, hbody,
      arenaHandlesDefsList_iff haB haS es hgs tgs hrest,
      List.map_cons, List.cons.injEq, Prod.mk.injEq, hi, hs, hu]
    constructor
    · rintro ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, t, htB, htS⟩, rest⟩
      cases Option.some.inj htS
      exact ⟨⟨h₁, h₂, h₃, htB⟩, rest⟩
    · rintro ⟨⟨h₁, h₂, h₃, htB⟩, rest⟩
      exact ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, tg.body, htB, rfl⟩, rest⟩

/-- `verifyAurmGoalHandles` agrees identically with `verifyAurmGoalTerms` for
any caller arena whose handles read back as the caller's terms and definitions. -/
theorem verifyAurmGoalHandles_eq_terms {src : HomoiconicArena} {aSrc : CamArena}
    (hSrc : toCamArena? src.nodes = some aSrc) {hdefs : List GoalHandleDef}
    {tdefs : List GoalDef}
    (hDefs : hdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, arenaGet? aSrc g.body.toNat)) =
      tdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)))
    {lhsH rhsH : CamHandle} {lhs rhs : ABT}
    (hLhs : arenaGet? aSrc lhsH.toNat = some lhs)
    (hRhs : arenaGet? aSrc rhsH.toNat = some rhs)
    (maxTrust : ExecModel) (bytes : ByteArray) :
    verifyAurmGoalHandles src hdefs lhsH rhsH maxTrust bytes =
      verifyAurmGoalTerms tdefs lhs rhs maxTrust bytes := by
  have srcOk : isCamArenaNodes src.nodes = true := by
    rw [isCamArenaNodes_eq_isSome, hSrc]; rfl
  unfold verifyAurmGoalHandles verifyAurmGoalTerms
  cases hd : decodeAurm bytes with
  | none => rfl
  | some b =>
    dsimp only
    rw [srcOk, Bool.true_and, isCamArenaNodes_eq_isSome]
    cases haB : toCamArena? b.camNodes with
    | none => simp
    | some aB =>
      apply Bool.eq_iff_iff.mpr
      simp only [Option.isSome_some, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      simp only [arenaHandlesEq_iff haB hSrc, hLhs, hRhs,
        arenaHandlesDefsList_iff haB hSrc b.envEntries.toList hdefs tdefs hDefs, DefsAt]
      constructor
      · rintro ⟨⟨⟨⟨⟨v, shape⟩, trust⟩, l', hlB, hlEq⟩, r', hrB, hrEq⟩, defsOk⟩
        cases Option.some.inj hlEq
        cases Option.some.inj hrEq
        exact ⟨⟨⟨v, shape⟩, trust⟩, hlB, hrB, defsOk⟩
      · rintro ⟨⟨⟨v, shape⟩, trust⟩, hlB, hrB, defsOk⟩
        exact ⟨⟨⟨⟨⟨v, shape⟩, trust⟩, lhs, hlB, rfl⟩, rhs, hrB, rfl⟩, defsOk⟩

/-- Soundness of the handle-to-handle goal verifier across independently
numbered caller and certificate arenas. -/
theorem verifyAurmGoalHandles_sound {src : HomoiconicArena} {aSrc : CamArena}
    (hSrc : toCamArena? src.nodes = some aSrc) {hdefs : List GoalHandleDef}
    {tdefs : List GoalDef}
    (hDefs : hdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, arenaGet? aSrc g.body.toNat)) =
      tdefs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)))
    {lhsH rhsH : CamHandle} {lhs rhs : ABT}
    (hLhs : arenaGet? aSrc lhsH.toNat = some lhs)
    (hRhs : arenaGet? aSrc rhsH.toNat = some rhs)
    {m : ExecModel} {bytes : ByteArray}
    (ok : verifyAurmGoalHandles src hdefs lhsH rhsH m bytes = true) :
    ConvRel (defsEnv tdefs) (defsUnfold tdefs) lhs rhs ∧ verifyAurmBundle bytes = true := by
  rw [verifyAurmGoalHandles_eq_terms hSrc hDefs hLhs hRhs m bytes] at ok
  have s := verifyAurmGoalTerms_sound ok
  exact ⟨s.1, s.2.1⟩

end Aurora.MicroKernel.AuroracMicro

end
