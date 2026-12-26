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

end Aurora.MicroKernel.AuroracMicro

end
