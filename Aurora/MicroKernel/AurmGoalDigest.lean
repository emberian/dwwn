module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
public import Aurora.MicroKernel.AurmArena
public import Aurora.Exec.KeccakBytes

/-!
# Goal digests

A caller who wants a bundle checked against a claim of its own names the two
terms and the environment by Keccak-384 digests. The digest of a term covers
the header bytes of its wire node and the digests of that node's children,
so it does not depend on how an arena numbers its nodes. `termDigests`
computes it for every handle of a node array and `abtDigest` for a term
with no arena. They agree (`termDigests_spec`), and two terms with one
digest are equal unless two different byte strings hashed on the way have
the same Keccak-384 value (`abtDigest_inj`).
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge
open Aurora.Prelude (Digest384)
open Aurora.Exec.KeccakDuplexMerkle (keccak384Bytes)
open Aurora.Core.ABT.HomoiconicArena (nodeCount kidsCount)

/-! ## Bytes -/

@[expose] def digestWords (d : Digest384) : List UInt64 := [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5]

/-- The 48 bytes of a digest: its six words, each little-endian. -/
@[expose] def digestBytes (d : Digest384) : ByteArray := (digestWords d).foldl wrU64 .empty

private theorem wrU32_size (bs : ByteArray) (v : Nat) : (wrU32 bs v).size = bs.size + 4 := by
  simp only [wrU32, wrU16, ByteArray.size_push]

private theorem wrU64_size (bs : ByteArray) (v : UInt64) : (wrU64 bs v).size = bs.size + 8 := by
  simp only [wrU64, wrU32_size]

theorem digestBytes_size (d : Digest384) : (digestBytes d).size = 48 := by
  simp only [digestBytes, digestWords, List.foldl_cons, List.foldl_nil, wrU64_size,
    ByteArray.size_empty]

theorem digestBytes_inj {a b : Digest384} (h : digestBytes a = digestBytes b) : a = b := by
  have ra := (read_fold wrU64 rdU64 (fun _ => True) (fun h _ => read_wrU64 h) (digestWords a)
    (fun _ _ => trivial) .empty (digestBytes a) (fun _ _ => rfl)).2 []
  have rb := (read_fold wrU64 rdU64 (fun _ => True) (fun h _ => read_wrU64 h) (digestWords b)
    (fun _ _ => trivial) .empty (digestBytes a) (by rw [h]; exact fun _ _ => rfl)).2 []
  have la : (digestWords a).length = 6 := rfl
  have lb : (digestWords b).length = 6 := rfl
  rw [la] at ra
  rw [lb] at rb
  have words : digestWords a = digestWords b := by
    simpa only [List.reverse_nil, List.nil_append] using
      congrArg Prod.fst (Option.some.inj (ra.symm.trans rb))
  cases a
  cases b
  simp only [digestWords, List.cons.injEq, and_true] at words
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := words
  subst h0 h1 h2 h3 h4 h5
  rfl

/-- Digests laid end to end. -/
@[expose] def digestsBytes : List Digest384 → ByteArray
  | [] => .empty
  | d :: ds => digestBytes d ++ digestsBytes ds

private theorem foldl_bytes_eq {α : Type} (f : α → ByteArray) (right : List α → ByteArray)
    (hnil : right [] = .empty) (hcons : ∀ x xs, right (x :: xs) = f x ++ right xs) :
    ∀ (xs : List α) (acc : ByteArray),
      xs.foldl (fun b x => b ++ f x) acc = acc ++ right xs
  | [], acc => by rw [List.foldl_nil, hnil, ByteArray.append_empty]
  | x :: xs, acc => by
    rw [List.foldl_cons, foldl_bytes_eq f right hnil hcons xs (acc ++ f x),
      ByteArray.append_assoc, ← hcons]

private theorem emptyWithCapacity_eq_empty (c : Nat) :
    ByteArray.emptyWithCapacity c = ByteArray.empty := rfl

/-- Preallocated left-to-right accumulation of child digests, avoiding
quadratic suffix copying on high-arity nodes. -/
@[expose] def digestsBytesFast (ds : List Digest384) : ByteArray :=
  ds.foldl (fun acc d => acc ++ digestBytes d) (ByteArray.emptyWithCapacity (48 * ds.length))

theorem digestsBytesFast_eq (ds : List Digest384) : digestsBytesFast ds = digestsBytes ds := by
  unfold digestsBytesFast
  rw [foldl_bytes_eq digestBytes digestsBytes rfl (fun _ _ => rfl),
    emptyWithCapacity_eq_empty, ByteArray.empty_append]

theorem digestsBytes_inj : ∀ {xs ys : List Digest384}, xs.length = ys.length →
    digestsBytes xs = digestsBytes ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, h => by
    simp only [digestsBytes] at h
    obtain ⟨h1, h2⟩ := (ByteArray.append_eq_append_iff_of_size_eq_left
      (by rw [digestBytes_size, digestBytes_size])).mp h
    rw [digestBytes_inj h1, digestsBytes_inj (Nat.succ.inj hl) h2]
  | [], _ :: _, hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega
  | _ :: _, [], hl, _ => by simp only [List.length_nil, List.length_cons] at hl; omega

/-- An eight byte tag, the little-endian u32 length of the body, the body. -/
@[expose] def tagged (tag : String) (body : ByteArray) : ByteArray :=
  wrU32 tag.toUTF8 body.size ++ body

theorem tagged_inj {tag : String} {x y : ByteArray} (h : tagged tag x = tagged tag y) : x = y :=
  ((ByteArray.append_eq_append_iff_of_size_eq_left
    (by rw [wrU32_size, wrU32_size])).mp h).2

theorem bytePrefix_append (a c : ByteArray) : BytePrefix a (a ++ c) := by
  intro i hi
  change (a ++ c).data[i]? = a.data[i]?
  rw [ByteArray.data_append, Array.getElem?_append_left hi]

/-- What is hashed for one node: its header bytes, then the digests of its children. -/
@[expose] def termPreimage (hd : WireHead) (kids : List Digest384) : ByteArray :=
  tagged "AURMTRM2" (hd.bytes ++ digestsBytesFast kids)

theorem termPreimage_inj {hd hd' : WireHead} {ds ds' : List Digest384}
    (fit : hd.words.length ≤ 257 ∧ hd.arity ≤ 255) (fit' : hd'.words.length ≤ 257 ∧ hd'.arity ≤ 255)
    (len : ds.length = hd.arity) (len' : ds'.length = hd'.arity)
    (h : termPreimage hd ds = termPreimage hd' ds') : hd = hd' ∧ ds = ds' := by
  have body := tagged_inj h
  rw [digestsBytesFast_eq, digestsBytesFast_eq] at body
  have p : BytePrefix hd.bytes (hd.bytes ++ digestsBytes ds) := bytePrefix_append _ _
  have p' : BytePrefix hd'.bytes (hd.bytes ++ digestsBytes ds) := by
    rw [body]
    exact bytePrefix_append _ _
  obtain ⟨hw, hwt, hh, ha⟩ := encodeHead_inj (by omega) (by omega) (by omega) (by omega) p p'
  have same : hd = hd' := by
    cases hd
    cases hd'
    simp only at hw hwt hh ha
    subst hw hwt hh ha
    rfl
  subst same
  exact ⟨rfl, digestsBytes_inj (len.trans len'.symm) ((ByteArray.append_right_inj _).mp body)⟩

/-! ## Digests of the handles of a node array -/

@[expose] def nodeDigest (ds : Array Digest384) (nd : AurmCamNode) : Digest384 :=
  keccak384Bytes (termPreimage (camHead nd) ((camKids nd).map fun e => (ds[e.2]?).getD default))

/-- The term digest of every handle, children first. -/
@[expose] def termDigests (nodes : Array AurmCamNode) : Array Digest384 :=
  nodes.foldl (fun ds nd => ds.push (nodeDigest ds nd)) #[]

/-! ## The digest of a term -/

mutual
  /-- The digest a handle has in any arena where it reads back as this term. -/
  @[expose] def abtDigest : ABT → Option Digest384
    | .bvar i =>
      match termHead? (.bvar i) with
      | some hd => some (keccak384Bytes (termPreimage hd []))
      | none => none
    | .node op kids =>
      match termHead? (.node op kids) with
      | some hd =>
        match kidsDigests hd.arity kids with
        | some ds => some (keccak384Bytes (termPreimage hd ds))
        | none => none
      | none => none

  /-- Digests of the first `n` children. -/
  @[expose] def kidsDigests : Nat → {ks : List Nat} → ScopedKids ks → Option (List Digest384)
    | 0, _, _ => some []
    | _ + 1, _, .nil => none
    | n + 1, _, .cons _ t rest =>
      match abtDigest t, kidsDigests n rest with
      | some d, some ds => some (d :: ds)
      | _, _ => none
end

@[expose] def listDigests : List ABT → Option (List Digest384)
  | [] => some []
  | t :: ts =>
    match abtDigest t, listDigests ts with
    | some d, some ds => some (d :: ds)
    | _, _ => none

theorem listDigests_cons {t : ABT} {ts : List ABT} {ds : List Digest384}
    (h : listDigests (t :: ts) = some ds) :
    ∃ d rest, abtDigest t = some d ∧ listDigests ts = some rest ∧ ds = d :: rest := by
  simp only [listDigests] at h
  split at h
  · rename_i d rest hd hr
    cases h
    exact ⟨d, rest, hd, hr, rfl⟩
  · cases h

theorem listDigests_length : ∀ {ts : List ABT} {ds : List Digest384},
    listDigests ts = some ds → ds.length = ts.length
  | [], _, h => by cases h; rfl
  | t :: ts, ds, h => by
    obtain ⟨d, rest, _, hr, rfl⟩ := listDigests_cons h
    simp only [List.length_cons, listDigests_length hr]

theorem kidsDigests_eq : ∀ (n : Nat) {ks : List Nat} (K : ScopedKids ks), n ≤ ks.length →
    kidsDigests n K = listDigests ((kidTerms K).take n)
  | 0, _, _, _ => by simp only [kidsDigests, List.take_zero, listDigests]
  | n + 1, _, .nil, h => by simp only [List.length_nil] at h; omega
  | n + 1, _, .cons k t rest, h => by
    simp only [kidsDigests, kidTerms, List.take_succ_cons, listDigests,
      kidsDigests_eq n rest (Nat.le_of_succ_le_succ h)]

/-- The digest of a term is the hash of its header and of the digests of the
children that header counts. -/
theorem abtDigest_some {t : ABT} {d : Digest384} :
    abtDigest t = some d ↔ ∃ hd ds, termHead? t = some hd ∧
      listDigests (hashedKids t) = some ds ∧ keccak384Bytes (termPreimage hd ds) = d := by
  cases t with
  | bvar i =>
    simp only [abtDigest, hashedKids, listDigests]
    cases h : termHead? (.bvar i) with
    | none => simp
    | some hd => simp
  | node op K =>
    cases h : termHead? (.node op K) with
    | none => simp [abtDigest, h]
    | some hd =>
      have le : hd.arity ≤ op.valence.length := by
        have b := (termHead?_bounds h).2.2
        rw [hashedKids_node h, List.length_take, kidTerms_length] at b
        omega
      simp only [abtDigest, h, kidsDigests_eq hd.arity K le, hashedKids_node h]
      cases hl : listDigests ((kidTerms K).take hd.arity) with
      | none => simp
      | some ds => simp

/-! ## One digest, one term -/

/-- Two different byte strings with the same Keccak-384 value. -/
@[expose] def KeccakClash (p q : ByteArray) : Prop :=
  p ≠ q ∧ keccak384Bytes p = keccak384Bytes q

/-- The byte strings hashed while computing the digest of a term: its own
preimage and those of the children its header counts, recursively. -/
inductive Hashed : ABT → ByteArray → Prop where
  | here {t : ABT} {hd : WireHead} {ds : List Digest384} : termHead? t = some hd →
      listDigests (hashedKids t) = some ds → Hashed t (termPreimage hd ds)
  | kid {t s : ABT} {p : ByteArray} : s ∈ hashedKids t → Hashed s p → Hashed t p

/-- A Keccak-384 collision between a string hashed for one term and a string
hashed for the other. -/
@[expose] def TermClash (s t : ABT) : Prop :=
  ∃ p q, Hashed s p ∧ Hashed t q ∧ KeccakClash p q

private theorem nodeCount_kid : {ks : List Nat} → (K : ScopedKids ks) → ∀ {s : ABT},
    s ∈ kidTerms K → nodeCount s ≤ kidsCount K
  | _, .nil, _, h => by simp only [kidTerms, List.not_mem_nil] at h
  | _, .cons k t rest, s, h => by
    simp only [kidTerms, List.mem_cons] at h
    simp only [kidsCount]
    rcases h with rfl | h
    · omega
    · have := nodeCount_kid rest h
      omega

private theorem nodeCount_hashed {s t : ABT} (h : s ∈ hashedKids t) : nodeCount s < nodeCount t := by
  cases t with
  | bvar i => simp only [hashedKids, List.not_mem_nil] at h
  | node op K =>
    simp only [hashedKids] at h
    have := nodeCount_kid K (List.mem_of_mem_take h)
    simp only [nodeCount]
    omega

private theorem listDigests_inj : ∀ {xs ys : List ABT} {ds : List Digest384},
    listDigests xs = some ds → listDigests ys = some ds →
    (∀ s ∈ xs, ∀ (t : ABT) (d : Digest384), abtDigest s = some d → abtDigest t = some d →
      s = t ∨ TermClash s t) →
    xs = ys ∨ ∃ s ∈ xs, ∃ t ∈ ys, TermClash s t
  | [], [], _, _, _, _ => .inl rfl
  | [], _ :: _, _, hx, hy, _ => by
    have lx := listDigests_length hx
    have ly := listDigests_length hy
    simp only [List.length_nil, List.length_cons] at lx ly
    omega
  | _ :: _, [], _, hx, hy, _ => by
    have lx := listDigests_length hx
    have ly := listDigests_length hy
    simp only [List.length_nil, List.length_cons] at lx ly
    omega
  | x :: xs, y :: ys, ds, hx, hy, ih => by
    obtain ⟨d, rest, hd, hr, rfl⟩ := listDigests_cons hx
    obtain ⟨d', rest', hd', hr', e⟩ := listDigests_cons hy
    cases e
    rcases ih x List.mem_cons_self y d hd hd' with same | clash
    · subst same
      rcases listDigests_inj hr hr' (fun s hs => ih s (List.mem_cons_of_mem _ hs)) with
        same | ⟨s, hs, t, ht, c⟩
      · exact .inl (by rw [same])
      · exact .inr ⟨s, List.mem_cons_of_mem _ hs, t, List.mem_cons_of_mem _ ht, c⟩
    · exact .inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, clash⟩

private theorem abtDigest_inj_aux : ∀ (n : Nat) (s t : ABT) (d : Digest384), nodeCount s ≤ n →
    abtDigest s = some d → abtDigest t = some d → s = t ∨ TermClash s t
  | 0, s, _, _, hn, _, _ => by
    cases s <;> simp only [nodeCount] at hn <;> omega
  | n + 1, s, t, d, hn, hs, ht => by
    obtain ⟨hd, ds, hh, hl, hk⟩ := abtDigest_some.mp hs
    obtain ⟨hd', ds', hh', hl', hk'⟩ := abtDigest_some.mp ht
    by_cases same : termPreimage hd ds = termPreimage hd' ds'
    · obtain ⟨bw, ba, blen⟩ := termHead?_bounds hh
      obtain ⟨bw', ba', blen'⟩ := termHead?_bounds hh'
      obtain ⟨rfl, rfl⟩ := termPreimage_inj ⟨bw, ba⟩ ⟨bw', ba'⟩
        ((listDigests_length hl).trans blen) ((listDigests_length hl').trans blen') same
      rcases listDigests_inj hl hl' (fun x hx y e hxe hye =>
          abtDigest_inj_aux n x y e (by have := nodeCount_hashed hx; omega) hxe hye) with
        eq | ⟨x, hx, y, hy, p, q, hp, hq, c⟩
      · exact .inl (termHead?_inj hh hh' eq)
      · exact .inr ⟨p, q, .kid hx hp, .kid hy hq, c⟩
    · exact .inr ⟨_, _, .here hh hl, .here hh' hl', same, hk.trans hk'.symm⟩

/-- Two terms with the same digest are the same term, or else two different
byte strings, each hashed while computing one of the two digests, have the
same Keccak-384 value. -/
theorem abtDigest_inj {s t : ABT} {d : Digest384} (hs : abtDigest s = some d)
    (ht : abtDigest t = some d) : s = t ∨ TermClash s t :=
  abtDigest_inj_aux (nodeCount s) s t d (Nat.le_refl _) hs ht

/-! ## The two computations agree -/

private theorem listDigests_kids {ts : Array ABT} {acc : Array Digest384} :
    ∀ (es : List (Nat × Nat)) (ks : List ABT), es.map (fun e => ts[e.2]?) = ks.map some →
    (∀ e ∈ es, ∀ t, ts[e.2]? = some t → ∃ d, acc[e.2]? = some d ∧ abtDigest t = some d) →
    listDigests ks = some (es.map fun e => (acc[e.2]?).getD default)
  | [], [], _, _ => rfl
  | e :: es, k :: ks, hm, hd => by
    simp only [List.map_cons, List.cons.injEq] at hm
    obtain ⟨d, hacc, hdig⟩ := hd e List.mem_cons_self k hm.1
    have rest := listDigests_kids es ks hm.2 (fun e' he' => hd e' (List.mem_cons_of_mem _ he'))
    simp only [listDigests, hdig, rest, List.map_cons, hacc, Option.getD_some]
  | [], _ :: _, hm, _ => by simp only [List.map_nil, List.map_cons] at hm; cases hm
  | _ :: _, [], hm, _ => by simp only [List.map_nil, List.map_cons] at hm; cases hm

/-- In an arena of representable nodes, the digest at a handle is the digest
of the term the handle reads back as. -/
theorem termDigests_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ nd ∈ nodes, camFits nd = true) :
    (termDigests nodes).size = nodes.size ∧
    ∀ (i : Nat) (d : Digest384), (termDigests nodes)[i]? = some d →
      ∃ t, ts[i]? = some t ∧ abtDigest t = some d := by
  unfold termDigests
  refine Array.foldl_induction (as := nodes)
    (fun n (acc : Array Digest384) => acc.size = n ∧
      ∀ (i : Nat) (d : Digest384), acc[i]? = some d → ∃ t, ts[i]? = some t ∧ abtDigest t = some d)
    ⟨rfl, by intro i d h; simp at h⟩ ?_
  intro i acc ⟨hsz, hacc⟩
  refine ⟨by rw [Array.size_push, hsz], ?_⟩
  intro j d hj
  rw [Array.getElem?_push] at hj
  split at hj
  · rename_i heq
    cases Option.some.inj hj
    obtain ⟨t, ht, hn, hl⟩ := rb.node i.val nodes[i] (Array.getElem?_eq_getElem i.isLt)
    have known : ∀ e ∈ camKids nodes[i], ∀ t', ts[e.2]? = some t' →
        ∃ d', acc[e.2]? = some d' ∧ abtDigest t' = some d' := by
      intro e he t' ht'
      have lt : e.2 < acc.size := by rw [hsz]; exact hl e he
      obtain ⟨t'', ht'', hd⟩ := hacc e.2 acc[e.2] (Array.getElem?_eq_getElem lt)
      cases Option.some.inj (ht''.symm.trans ht')
      exact ⟨acc[e.2], Array.getElem?_eq_getElem lt, hd⟩
    have fit := fits nodes[i] (Array.getElem_mem i.isLt)
    obtain ⟨hh, hk⟩ := hn.termHead fit (by
      intro e he key K big hts
      obtain ⟨d', _, hd'⟩ := known e he _ hts
      obtain ⟨hd0, _, h0, _⟩ := abtDigest_some.mp hd'
      rw [termHead?_marker K big] at h0
      cases h0)
    refine ⟨t, by rw [heq, hsz]; exact ht, ?_⟩
    exact abtDigest_some.mpr ⟨_, _, hh, listDigests_kids _ _ hk known, rfl⟩
  · exact hacc j d hj

/-- Two handles, in two arenas of representable nodes, with the same digest
read back as the same term, or else exhibit a Keccak-384 collision between
strings hashed for the two terms. -/
theorem termDigests_inj {nodes₁ nodes₂ : Array AurmCamNode} {ts₁ ts₂ : Array ABT}
    (rb₁ : Readback nodes₁ ts₁) (fits₁ : ∀ nd ∈ nodes₁, camFits nd = true)
    (rb₂ : Readback nodes₂ ts₂) (fits₂ : ∀ nd ∈ nodes₂, camFits nd = true)
    {h₁ h₂ : Nat} {d : Digest384} (d₁ : (termDigests nodes₁)[h₁]? = some d)
    (d₂ : (termDigests nodes₂)[h₂]? = some d) :
    ∃ s t, ts₁[h₁]? = some s ∧ ts₂[h₂]? = some t ∧ (s = t ∨ TermClash s t) := by
  obtain ⟨s, hs, ds⟩ := (termDigests_spec rb₁ fits₁).2 h₁ d d₁
  obtain ⟨t, ht, dt⟩ := (termDigests_spec rb₂ fits₂).2 h₂ d d₂
  exact ⟨s, t, hs, ht, abtDigest_inj ds dt⟩

/-- The digest recorded for a handle that reads back. -/
theorem termDigests_at {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ nd ∈ nodes, camFits nd = true) {i : Nat} {t : ABT} (h : ts[i]? = some t) :
    ∃ d, (termDigests nodes)[i]? = some d ∧ abtDigest t = some d := by
  obtain ⟨size, spec⟩ := termDigests_spec rb fits
  have lt : i < (termDigests nodes).size := by
    obtain ⟨hli, _⟩ := Array.getElem?_eq_some_iff.mp h
    rwa [size, ← rb.size]
  obtain ⟨t', ht', hd⟩ := spec i _ (Array.getElem?_eq_getElem lt)
  cases Option.some.inj (ht'.symm.trans h)
  exact ⟨_, Array.getElem?_eq_getElem lt, hd⟩

/-! ## The environment digest -/

/-- One definition as a caller states it. -/
structure GoalDef where
  symId : Nat
  envSealed : Bool
  unfoldAllowed : Bool
  body : ABT
  deriving DecidableEq

/-- A definition in the environment preimage: little-endian u32 symbol, sealed
byte, unfold byte, digest of the body. -/
@[expose] def defBytes (symId : Nat) (envSealed unfoldAllowed : Bool) (body : Digest384) :
    ByteArray :=
  wrU8 (wrU8 (wrU32 .empty symId) (if envSealed then 1 else 0)) (if unfoldAllowed then 1 else 0) ++
    digestBytes body

theorem defBytes_size (i : Nat) (s u : Bool) (d : Digest384) : (defBytes i s u d).size = 54 := by
  simp only [defBytes, ByteArray.size_append, wrU8, ByteArray.size_push, wrU32_size,
    ByteArray.size_empty, digestBytes_size]

private theorem bit_inj {x y : Bool} (h : (if x then (1 : UInt8) else 0) = if y then 1 else 0) :
    x = y := by
  cases x <;> cases y <;> first | rfl | exact absurd h (by decide)

theorem defBytes_inj {i i' : Nat} {s s' u u' : Bool} {d d' : Digest384}
    (fit : i < 4294967296) (fit' : i' < 4294967296)
    (h : defBytes i s u d = defBytes i' s' u' d') : i = i' ∧ s = s' ∧ u = u' ∧ d = d' := by
  unfold defBytes at h
  obtain ⟨head, dig⟩ := (ByteArray.append_eq_append_iff_of_size_eq_left
    (by simp only [wrU8, ByteArray.size_push, wrU32_size])).mp h
  obtain ⟨p1, e1⟩ := read_wrU8 (b := wrU8 (wrU8 (wrU32 .empty i) (if s then 1 else 0))
    (if u then 1 else 0)) (fun _ _ => rfl)
  obtain ⟨p1', e1'⟩ := read_wrU8 (a := wrU8 (wrU32 .empty i') (if s' then 1 else 0))
    (v := if u' then 1 else 0) (b := wrU8 (wrU8 (wrU32 .empty i) (if s then 1 else 0))
    (if u then 1 else 0)) (by rw [head]; exact fun _ _ => rfl)
  have sz1 : (wrU8 (wrU32 ByteArray.empty i') (if s' then 1 else 0)).size =
      (wrU8 (wrU32 ByteArray.empty i) (if s then 1 else 0)).size := by
    simp only [wrU8, ByteArray.size_push, wrU32_size]
  rw [sz1] at e1'
  have hu := bit_inj (congrArg Prod.fst (Option.some.inj (e1.symm.trans e1')))
  obtain ⟨p2, e2⟩ := read_wrU8 p1
  obtain ⟨p2', e2'⟩ := read_wrU8 p1'
  have sz2 : (wrU32 ByteArray.empty i').size = (wrU32 ByteArray.empty i).size := by
    simp only [wrU32_size]
  rw [sz2] at e2'
  have hs := bit_inj (congrArg Prod.fst (Option.some.inj (e2.symm.trans e2')))
  obtain ⟨_, e3⟩ := read_wrU32 p2 fit
  obtain ⟨_, e3'⟩ := read_wrU32 p2' fit'
  have hi : i = i' := congrArg Prod.fst (Option.some.inj (e3.symm.trans e3'))
  exact ⟨hi, hs, hu, digestBytes_inj dig⟩

/-- Symbol, sealed, unfoldable, digest of the body. -/
abbrev DefRow := Nat × Bool × Bool × Digest384

@[expose] def envBody : List DefRow → ByteArray
  | [] => .empty
  | r :: rest => defBytes r.1 r.2.1 r.2.2.1 r.2.2.2 ++ envBody rest

/-- Preallocated left-to-right accumulation of environment definition rows,
avoiding quadratic suffix copying. -/
@[expose] def envBodyFast (rs : List DefRow) : ByteArray :=
  rs.foldl (fun acc r => acc ++ defBytes r.1 r.2.1 r.2.2.1 r.2.2.2)
    (ByteArray.emptyWithCapacity (54 * rs.length))

theorem envBodyFast_eq (rs : List DefRow) : envBodyFast rs = envBody rs := by
  unfold envBodyFast
  rw [foldl_bytes_eq (fun r : DefRow => defBytes r.1 r.2.1 r.2.2.1 r.2.2.2) envBody
    rfl (fun _ _ => rfl), emptyWithCapacity_eq_empty, ByteArray.empty_append]

theorem envBody_size : ∀ rows : List DefRow, (envBody rows).size = 54 * rows.length
  | [] => rfl
  | r :: rest => by
    simp only [envBody, ByteArray.size_append, defBytes_size, envBody_size rest, List.length_cons]
    omega

theorem envBody_inj : ∀ {xs ys : List DefRow}, (∀ r ∈ xs, r.1 < 4294967296) →
    (∀ r ∈ ys, r.1 < 4294967296) → envBody xs = envBody ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by
    have sz := congrArg ByteArray.size h
    simp only [envBody_size, List.length_nil, List.length_cons] at sz
    omega
  | _ :: _, [], _, _, h => by
    have sz := congrArg ByteArray.size h
    simp only [envBody_size, List.length_nil, List.length_cons] at sz
    omega
  | (i, s, u, d) :: xs, (i', s', u', d') :: ys, fx, fy, h => by
    simp only [envBody] at h
    obtain ⟨h1, h2⟩ := (ByteArray.append_eq_append_iff_of_size_eq_left
      (by rw [defBytes_size, defBytes_size])).mp h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := defBytes_inj (fx _ List.mem_cons_self) (fy _ List.mem_cons_self) h1
    rw [envBody_inj (fun r hr => fx r (List.mem_cons_of_mem _ hr))
      (fun r hr => fy r (List.mem_cons_of_mem _ hr)) h2]

/-- What is hashed for an environment: every definition in order. -/
@[expose] def envPreimage (rows : List DefRow) : ByteArray := tagged "AURMENV2" (envBodyFast rows)

@[expose] def envRows (ds : Array Digest384) (env : Array AurmEnvEntry) : List DefRow :=
  env.toList.map fun e => (e.symId, e.envSealed, e.unfoldAllowed, (ds[e.bodyH]?).getD default)

/-- The digest of the definitions of a bundle, given the digests of its handles. -/
@[expose] def envDigestOf (ds : Array Digest384) (env : Array AurmEnvEntry) : Digest384 :=
  keccak384Bytes (envPreimage (envRows ds env))

@[expose] def envDigest (nodes : Array AurmCamNode) (env : Array AurmEnvEntry) : Digest384 :=
  envDigestOf (termDigests nodes) env

@[expose] def defRows : List GoalDef → Option (List DefRow)
  | [] => some []
  | g :: rest =>
    match abtDigest g.body, defRows rest with
    | some d, some rows =>
      if g.symId < 4294967296 then some ((g.symId, g.envSealed, g.unfoldAllowed, d) :: rows)
      else none
    | _, _ => none

/-- The environment digest of a caller's own list of definitions. -/
@[expose] def defsDigest (defs : List GoalDef) : Option Digest384 :=
  (defRows defs).map fun rows => keccak384Bytes (envPreimage rows)

theorem defRows_cons {g : GoalDef} {rest : List GoalDef} {rows : List DefRow}
    (h : defRows (g :: rest) = some rows) :
    ∃ d tail, abtDigest g.body = some d ∧ defRows rest = some tail ∧ g.symId < 4294967296 ∧
      rows = (g.symId, g.envSealed, g.unfoldAllowed, d) :: tail := by
  simp only [defRows] at h
  split at h
  · rename_i d tail hd ht
    split at h
    · rename_i lt
      cases h
      exact ⟨d, tail, hd, ht, lt, rfl⟩
    · cases h
  · cases h

theorem defRows_small : ∀ {defs : List GoalDef} {rows : List DefRow}, defRows defs = some rows →
    ∀ r ∈ rows, r.1 < 4294967296
  | [], _, h => by cases h; intro r hr; cases hr
  | g :: rest, rows, h => by
    obtain ⟨d, tail, _, ht, lt, rfl⟩ := defRows_cons h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact lt
    · exact defRows_small ht r hr

/-- The definitions of a bundle read back: each entry with the term at its body
handle, under a lookup of handles. -/
@[expose] def DefsAt (get : Nat → Option ABT) (env : Array AurmEnvEntry) (defs : List GoalDef) :
    Prop :=
  env.toList.map (fun e => (e.symId, e.envSealed, e.unfoldAllowed, get e.bodyH)) =
    defs.map fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)

instance (get : Nat → Option ABT) (env : Array AurmEnvEntry) (defs : List GoalDef) :
    Decidable (DefsAt get env defs) := by
  unfold DefsAt
  letI : DecidableEq ABT := readbackEq
  infer_instance

private theorem defRows_at {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ nd ∈ nodes, camFits nd = true) :
    ∀ (es : List AurmEnvEntry) (gs : List GoalDef),
      es.map (fun e => (e.symId, e.envSealed, e.unfoldAllowed, ts[e.bodyH]?)) =
        gs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)) →
      (∀ e ∈ es, e.symId < 4294967296) →
      defRows gs = some (es.map fun e =>
        (e.symId, e.envSealed, e.unfoldAllowed, ((termDigests nodes)[e.bodyH]?).getD default))
  | [], [], _, _ => rfl
  | e :: es, g :: gs, hm, small => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨hi, hs, hu, hb⟩, rest⟩ := hm
    obtain ⟨d, hd, hdig⟩ := termDigests_at rb fits hb
    have tail := defRows_at rb fits es gs rest (fun e' he' => small e' (List.mem_cons_of_mem _ he'))
    have lt : g.symId < 4294967296 := hi ▸ small e List.mem_cons_self
    simp only [defRows, hdig, tail, lt, ↓reduceIte, List.map_cons, hd, Option.getD_some, hi, hs, hu]
  | [], _ :: _, hm, _ => by simp only [List.map_nil, List.map_cons] at hm; cases hm
  | _ :: _, [], hm, _ => by simp only [List.map_nil, List.map_cons] at hm; cases hm

/-- In an arena of representable nodes, the environment digest of a bundle is
the digest of its definitions read back. -/
theorem envDigest_spec {nodes : Array AurmCamNode} {ts : Array ABT} (rb : Readback nodes ts)
    (fits : ∀ nd ∈ nodes, camFits nd = true) {env : Array AurmEnvEntry} {defs : List GoalDef}
    (at_ : DefsAt (fun i => ts[i]?) env defs) (small : ∀ e ∈ env.toList, e.symId < 4294967296) :
    defsDigest defs = some (envDigest nodes env) := by
  unfold defsDigest
  rw [defRows_at rb fits env.toList defs at_ small]
  rfl

/-- The global environment a list of definitions denotes. -/
@[expose] def defsEnv (defs : List GoalDef) : Judge.GlobalEnv := fun id =>
  (defs.find? (fun g => g.symId == id)).map fun g => (g.body, g.envSealed)

@[expose] def defsUnfold (defs : List GoalDef) : UnfoldSet := fun id =>
  ((defs.find? (fun g => g.symId == id)).map (·.unfoldAllowed)).getD false

private theorem find_defs {get : Nat → Option ABT} (id : Nat) :
    ∀ (es : List AurmEnvEntry) (gs : List GoalDef),
      es.map (fun e => (e.symId, e.envSealed, e.unfoldAllowed, get e.bodyH)) =
        gs.map (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body)) →
      (es.find? (fun e => e.symId == id)).map
          (fun e => (e.symId, e.envSealed, e.unfoldAllowed, get e.bodyH)) =
        (gs.find? (fun g => g.symId == id)).map
          (fun g => (g.symId, g.envSealed, g.unfoldAllowed, some g.body))
  | [], [], _ => rfl
  | e :: es, g :: gs, hm => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
    obtain ⟨⟨hi, hs, hu, hb⟩, rest⟩ := hm
    simp only [List.find?_cons, hi]
    cases hid : g.symId == id
    · exact find_defs id es gs rest
    · simp only [Option.map_some, hi, hs, hu, hb]
  | [], _ :: _, hm => by simp only [List.map_nil, List.map_cons] at hm; cases hm
  | _ :: _, [], hm => by simp only [List.map_nil, List.map_cons] at hm; cases hm

/-- The environment and unfolding policy of a bundle are those of its
definitions read back. -/
theorem toGlobalEnv_defs {b : AurmBundle} {a : Aurora.Proof.PresSquares.CamArena}
    (ha : toCamArena? b.camNodes = some a)
    {defs : List GoalDef} (at_ : DefsAt (arenaGet? a) b.envEntries defs) :
    b.toGlobalEnv = defsEnv defs ∧ b.toUnfoldSet = defsUnfold defs := by
  constructor
  · funext id
    have h := find_defs (get := arenaGet? a) id b.envEntries.toList defs at_
    unfold AurmBundle.toGlobalEnv AurmBundle.envAt defsEnv findEnvEntry
    rw [ha]
    cases he : b.envEntries.toList.find? (fun e => e.symId == id) with
    | none =>
      rw [he] at h
      cases hg : defs.find? (fun g => g.symId == id) with
      | none => rfl
      | some g => rw [hg] at h; cases h
    | some e =>
      rw [he] at h
      cases hg : defs.find? (fun g => g.symId == id) with
      | none => rw [hg] at h; cases h
      | some g =>
        rw [hg] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        simp only [Option.bind_some, Option.bind_eq_bind, h.2.2.2, h.2.1, Option.map_some,
          Option.pure_def]
  · funext id
    have h := find_defs (get := arenaGet? a) id b.envEntries.toList defs at_
    unfold AurmBundle.toUnfoldSet defsUnfold findEnvEntry
    cases he : b.envEntries.toList.find? (fun e => e.symId == id) with
    | none =>
      rw [he] at h
      cases hg : defs.find? (fun g => g.symId == id) with
      | none => rfl
      | some g => rw [hg] at h; cases h
    | some e =>
      rw [he] at h
      cases hg : defs.find? (fun g => g.symId == id) with
      | none => rw [hg] at h; cases h
      | some g =>
        rw [hg] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        simp only [Option.map_some, Option.getD_some, h.2.2.1]

/-- A Keccak-384 collision behind two lists of definitions with one digest:
between the two environment preimages, or between strings hashed for two
bodies. -/
@[expose] def DefsClash (xs ys : List GoalDef) : Prop :=
  (∃ rx ry, defRows xs = some rx ∧ defRows ys = some ry ∧
    KeccakClash (envPreimage rx) (envPreimage ry)) ∨
  ∃ x ∈ xs, ∃ y ∈ ys, TermClash x.body y.body

private theorem defRows_inj : ∀ {xs ys : List GoalDef} {rows : List DefRow},
    defRows xs = some rows → defRows ys = some rows →
    xs = ys ∨ ∃ x ∈ xs, ∃ y ∈ ys, TermClash x.body y.body
  | [], [], _, _, _ => .inl rfl
  | [], y :: ys, _, hx, hy => by
    cases hx
    obtain ⟨_, _, _, _, _, e⟩ := defRows_cons hy
    cases e
  | x :: xs, [], _, hx, hy => by
    cases hy
    obtain ⟨_, _, _, _, _, e⟩ := defRows_cons hx
    cases e
  | x :: xs, y :: ys, rows, hx, hy => by
    obtain ⟨d, tail, hd, ht, _, rfl⟩ := defRows_cons hx
    obtain ⟨d', tail', hd', ht', _, e⟩ := defRows_cons hy
    simp only [List.cons.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨hi, hs, hu, rfl⟩, rfl⟩ := e
    rcases abtDigest_inj hd hd' with same | clash
    · have head : x = y := by
        cases x
        cases y
        simp only at hi hs hu same
        subst hi hs hu same
        rfl
      subst head
      rcases defRows_inj ht ht' with same | ⟨a, ha, c, hc, clash⟩
      · exact .inl (by rw [same])
      · exact .inr ⟨a, List.mem_cons_of_mem _ ha, c, List.mem_cons_of_mem _ hc, clash⟩
    · exact .inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, clash⟩

/-- Two lists of definitions with the same digest are the same list, or else
exhibit a Keccak-384 collision between strings hashed for the two. -/
theorem defsDigest_inj {xs ys : List GoalDef} {d : Digest384} (hx : defsDigest xs = some d)
    (hy : defsDigest ys = some d) : xs = ys ∨ DefsClash xs ys := by
  obtain ⟨rx, hrx, kx⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨ry, hry, ky⟩ := Option.map_eq_some_iff.mp hy
  by_cases same : envPreimage rx = envPreimage ry
  · have hbody := tagged_inj same
    rw [envBodyFast_eq, envBodyFast_eq] at hbody
    have rows : rx = ry := envBody_inj (defRows_small hrx) (defRows_small hry) hbody
    subst rows
    rcases defRows_inj hrx hry with eq | clash
    · exact .inl eq
    · exact .inr (.inr clash)
  · exact .inr (.inl ⟨rx, ry, hrx, hry, same, kx.trans ky.symm⟩)

end Aurora.MicroKernel.AuroracMicro

end
