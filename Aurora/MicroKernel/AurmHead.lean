module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

import all Aurora.Core.ABTAndCAM.Kernel
import all Aurora.Core.ModesAndGrades
public import Aurora.MicroKernel.AurmLower

/-!
# The wire header of a term

A wire node lowers to a term. `termHead?` goes back: from a term it recovers
the header of the node that denotes it (operator words, weight, hidden bit,
arity), and `hashedKids` the terms of that node's children. The two
directions are stated separately. A representable node read back as a term
has its own header (`NodeAt.termHead`), and a term is determined by its
header and those child terms (`termHead?_inj`).
-/

public section

-- Keep generated case dispatch independent of the bit-mask library.
set_option backward.match.sparseCases false

namespace Aurora.MicroKernel.AuroracMicro

open Aurora.Core
open Aurora.Core.ABT
open Aurora.Core.Judge

/-- What a wire frame holds before its scopes and child handles. -/
structure WireHead where
  words : List UInt64
  weight : UInt64
  hidden : Bool
  arity : Nat
  deriving DecidableEq, Repr

@[expose] def camHead (nd : AurmCamNode) : WireHead :=
  ⟨(camFrame nd).1, (camFrame nd).2.1, (camFrame nd).2.2, (camKids nd).length⟩

/-- The header bytes as the frame encoder writes them. -/
@[expose] def WireHead.bytes (h : WireHead) : ByteArray :=
  encodeHead .empty h.words h.weight h.hidden h.arity

/-- A frame is its header followed by one scope and handle per child. -/
theorem encodeCamNode_head (nd : AurmCamNode) :
    encodeCamNode .empty nd = (camKids nd).foldl wrEdge (camHead nd).bytes := by
  cases nd <;> rfl

/-- Two representable nodes with the same header and the same children are equal. -/
theorem camNode_ext {a b : AurmCamNode} (fa : camFits a = true) (fb : camFits b = true)
    (head : camHead a = camHead b) (kids : camKids a = camKids b) : a = b := by
  have ha := nodeOfFrame_camFrame fa
  have hb := nodeOfFrame_camFrame fb
  have h1 : (camFrame a).1 = (camFrame b).1 := congrArg WireHead.words head
  have h2 : (camFrame a).2.1 = (camFrame b).2.1 := congrArg WireHead.weight head
  have h3 : (camFrame a).2.2 = (camFrame b).2.2 := congrArg WireHead.hidden head
  rw [h1, h2, h3, kids] at ha
  exact Option.some.inj (ha.symm.trans hb)

/-! ## The marker key -/

/-- The value `opaqueKey` folds a list of words to. -/
@[expose] def keyOf (xs : List UInt64) : Nat :=
  xs.foldl (fun k x => k * 18446744073709551616 + x.toNat) 1

/-- The base 2^64 digits of a key below its leading one, most significant first. -/
@[expose] def keyWords : Nat → Nat → List UInt64 → Option (List UInt64)
  | 0, _, _ => none
  | fuel + 1, k, acc =>
    if k = 1 then some acc
    else if k = 0 then none
    else keyWords fuel (k / 18446744073709551616)
      (UInt64.ofNat (k % 18446744073709551616) :: acc)

theorem opaqueKey_eq (nd : AurmCamNode) :
    opaqueKey nd =
      keyOf ((camFrame nd).2.1 :: (if (camFrame nd).2.2 then 1 else 0) :: (camFrame nd).1) := by
  cases nd <;> rfl

theorem keyOf_snoc (xs : List UInt64) (x : UInt64) :
    keyOf (xs ++ [x]) = keyOf xs * 18446744073709551616 + x.toNat := by
  simp only [keyOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldKey_ge : ∀ (xs : List UInt64) (k : Nat),
    k ≤ xs.foldl (fun k x => k * 18446744073709551616 + x.toNat) k
  | [], _ => Nat.le_refl _
  | x :: xs, k => by
    rw [List.foldl_cons]
    exact Nat.le_trans
      (Nat.le_trans (Nat.le_mul_of_pos_right k (by decide)) (Nat.le_add_right _ _))
      (foldKey_ge xs _)

theorem keyOf_pos (xs : List UInt64) : 1 ≤ keyOf xs := foldKey_ge xs 1

theorem keyOf_cons_ge (x : UInt64) (xs : List UInt64) :
    18446744073709551616 ≤ keyOf (x :: xs) := by
  unfold keyOf
  rw [List.foldl_cons]
  exact Nat.le_trans
    (by rw [Nat.one_mul]; exact Nat.le_add_right _ _)
    (foldKey_ge xs _)

theorem keyWords_keyOf : ∀ (r : List UInt64) (fuel : Nat) (acc : List UInt64), r.length < fuel →
    keyWords fuel (keyOf r.reverse) acc = some (r.reverse ++ acc)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], fuel + 1, acc, _ => by
    simp only [List.reverse_nil, keyOf, List.foldl_nil, keyWords, ↓reduceIte, List.nil_append]
  | x :: r, fuel + 1, acc, h => by
    have ih := keyWords_keyOf r fuel (x :: acc) (Nat.lt_of_succ_lt_succ h)
    have pos := keyOf_pos r.reverse
    have lt := x.toNat_lt
    rw [List.reverse_cons, keyOf_snoc]
    have hge : 18446744073709551616 ≤ keyOf r.reverse * 18446744073709551616 + x.toNat :=
      Nat.le_trans (Nat.le_mul_of_pos_left 18446744073709551616 pos) (Nat.le_add_right _ _)
    have hne1 : keyOf r.reverse * 18446744073709551616 + x.toNat ≠ 1 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 1 < 18446744073709551616) hge)
    have hne0 : keyOf r.reverse * 18446744073709551616 + x.toNat ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 18446744073709551616) hge)
    have hdiv : (keyOf r.reverse * 18446744073709551616 + x.toNat) / 18446744073709551616 =
        keyOf r.reverse := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 18446744073709551616),
        Nat.div_eq_of_lt lt, Nat.zero_add]
    have hmod : (keyOf r.reverse * 18446744073709551616 + x.toNat) % 18446744073709551616 =
        x.toNat := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
    rw [keyWords]
    simp only [hne1, hne0, ↓reduceIte, hdiv, hmod, UInt64.ofNat_toNat]
    rw [ih, List.append_assoc]
    rfl

theorem keyOf_keyWords : ∀ (fuel k : Nat) (acc ys : List UInt64),
    keyWords fuel k acc = some ys → ∃ xs, ys = xs ++ acc ∧ keyOf xs = k
  | 0, _, _, _, h => by simp only [keyWords] at h; cases h
  | fuel + 1, k, acc, ys, h => by
    rw [keyWords] at h
    split at h
    · rename_i h1
      cases h
      exact ⟨[], rfl, h1.symm⟩
    · split at h
      · cases h
      · obtain ⟨xs, hy, hk⟩ := keyOf_keyWords fuel _ _ _ h
        refine ⟨xs ++ [UInt64.ofNat (k % 18446744073709551616)], ?_, ?_⟩
        · rw [hy, List.append_assoc]
          rfl
        · have digit : (UInt64.ofNat (k % 18446744073709551616)).toNat =
              k % 18446744073709551616 :=
            UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
          rw [keyOf_snoc, hk, digit, Nat.mul_comm, Nat.div_add_mod]

/-! ## Child terms -/

@[expose] def kidTerms : {ks : List Nat} → ScopedKids ks → List ABT
  | _, .nil => []
  | _, .cons _ t rest => t :: kidTerms rest

theorem kidTerms_length : {ks : List Nat} → (K : ScopedKids ks) → (kidTerms K).length = ks.length
  | _, .nil => rfl
  | _, .cons _ _ rest => by simp only [kidTerms, List.length_cons, kidTerms_length rest]

theorem kidTerms_inj : {ks : List Nat} → (K K' : ScopedKids ks) → kidTerms K = kidTerms K' → K = K'
  | _, .nil, .nil, _ => rfl
  | _, .cons k t rest, .cons _ t' rest', h => by
    simp only [kidTerms, List.cons.injEq] at h
    rw [h.1, kidTerms_inj rest rest' h.2]

theorem kidTerms_appendMarker (key : Nat) : {ks : List Nat} → (K : ScopedKids ks) →
    kidTerms (appendMarker key K) = kidTerms K ++ [.node (.Con key 0) .nil]
  | _, .nil => rfl
  | _, .cons k t K => by
    simp only [appendMarker, kidTerms, kidTerms_appendMarker key K, List.cons_append]

theorem KidsAt.terms {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)} {K : ScopedKids ks}
    (h : KidsAt ts ks kids K) : kids.map (fun e => ts[e.2]?) = (kidTerms K).map some := by
  induction h with
  | nil => rfl
  | cons hk _ ih => simp only [List.map_cons, kidTerms, hk, ih]

theorem KidsAt.mem {ts : Array ABT} {ks : List Nat} {kids : List (Nat × Nat)} {K : ScopedKids ks}
    (h : KidsAt ts ks kids K) {s : ABT} (hs : s ∈ kidTerms K) :
    ∃ e ∈ kids, ts[e.2]? = some s := by
  induction h with
  | nil => simp only [kidTerms, List.not_mem_nil] at hs
  | cons hk _ ih =>
    simp only [kidTerms, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact ⟨_, List.mem_cons_self, hk⟩
    · obtain ⟨e, he, ht⟩ := ih hs
      exact ⟨e, List.mem_cons_of_mem _ he, ht⟩

private theorem mem_of_last {α : Type} : ∀ {l : List α} {x : α}, l.getLast? = some x → x ∈ l
  | [], _, h => by simp only [List.getLast?_nil] at h; cases h
  | [a], _, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    rw [h]
    exact List.mem_cons_self
  | a :: b :: l, x, h => by
    rw [List.getLast?_cons_cons] at h
    exact List.mem_cons_of_mem _ (mem_of_last h)

private theorem split_last {α : Type} : ∀ (l : List α) (n : Nat) (x : α),
    l.length = n + 1 → l.getLast? = some x → l = l.take n ++ [x]
  | [], _, _, h, _ => by cases h
  | [a], n, x, h, g => by
    have hn : n = 0 := by simpa only [List.length_singleton, Nat.right_eq_add] using h
    subst hn
    simp only [List.getLast?_singleton, Option.some.injEq] at g
    rw [g]
    rfl
  | a :: b :: l, n, x, h, g => by
    cases n with
    | zero => cases h
    | succ n =>
      rw [List.getLast?_cons_cons] at g
      have ih := split_last (b :: l) n x (by simpa only [List.length_cons, Nat.add_right_cancel_iff] using h) g
      rw [List.take_succ_cons, List.cons_append, ← ih]

/-! ## From a term to its header -/

@[expose] def varHead (i : Nat) (hid : Bool) : WireHead := ⟨[0, i.toUInt64], 1, hid, 0⟩

/-- A kernel operator in ordinary form, when its fields fit the wire. -/
@[expose] def plainHead? (op : KernelOp) : Option WireHead :=
  if decide ((AuroraOp.kernel op).fields.length ≤ 257) &&
      (AuroraOp.kernel op).fields.all (fun n => decide (n < 18446744073709551616)) &&
      camArityFits (.kernel op) && decide (op.valence.length ≤ 255)
  then some ⟨(AuroraOp.kernel op).fields.map Nat.toUInt64, 1, false, op.valence.length⟩
  else none

/-- An extension, weighted or hidden node, recovered from the key of its marker. -/
@[expose] def extHead? (key : Nat) (arms : List Nat) : Option WireHead :=
  match keyWords 260 key [] with
  | some (w :: h :: words) =>
    match (if h = 0 then some false else if h = 1 then some true else none), opOfWords words with
    | some hid, some op =>
      if (plainOp? (.opNode op [] w hid)).isNone && (arms == op.valence ++ [0]) &&
          decide (words.length ≤ 257) && decide (op.valence.length ≤ 255)
      then some ⟨words, w, hid, op.valence.length⟩
      else none
    | _, _ => none
  | _ => none

/-- The tag of a nullary constructor. -/
@[expose] def markerKey? : ABT → Option Nat
  | .node (.Con key 0) _ => some key
  | _ => none

theorem markerKey?_some {t : ABT} {key : Nat} (h : markerKey? t = some key) :
    ∃ K : ScopedKids (KernelOp.Con key 0).valence, t = .node (.Con key 0) K := by
  unfold markerKey? at h
  split at h
  · cases h
    exact ⟨_, rfl⟩
  · cases h

/-- The two shapes lowering reserves: a constructor outside the wire range over a
variable is a hidden variable, and a cocase whose last arm is a constructor
outside the wire range is an extension. `none` leaves the operator ordinary. -/
@[expose] def specialHead? : KernelOp → List ABT → Option (Option WireHead)
  | .Con tag n, kids =>
    if tag < 18446744073709551616 then none
    else some (match kids with
      | [.bvar i] =>
        if tag = 18446744073709551616 ∧ n = 1 ∧ i < 18446744073709551616
        then some (varHead i true) else none
      | _ => none)
  | .Cocase arms, kids =>
    match kids.getLast?.bind markerKey? with
    | some key => if key < 18446744073709551616 then none else some (extHead? key arms)
    | none => none
  | _, _ => none

/-- The header of the wire node that denotes the term, if there is one. -/
@[expose] def termHead? : ABT → Option WireHead
  | .bvar i => if i < 18446744073709551616 then some (varHead i false) else none
  | .node op kids =>
    match specialHead? op (kidTerms kids) with
    | some special => special
    | none => plainHead? op

/-- The terms of that node's children, in order. -/
@[expose] def hashedKids : ABT → List ABT
  | .bvar _ => []
  | .node op kids => (kidTerms kids).take (((termHead? (.node op kids)).map (·.arity)).getD 0)

theorem hashedKids_node {op : KernelOp} {K : ScopedKids op.valence} {hd : WireHead}
    (h : termHead? (.node op K) = some hd) :
    hashedKids (.node op K) = (kidTerms K).take hd.arity := by
  simp only [hashedKids, h, Option.map_some, Option.getD_some]

theorem opOfWords_var (x : UInt64) : opOfWords [0, x] = none := rfl

theorem plainOp?_kids (op : AuroraOp) (kids : List (Nat × Nat)) (w : UInt64) (hid : Bool) :
    plainOp? (.opNode op kids w hid) = plainOp? (.opNode op [] w hid) := by
  cases op <;> rfl

/-! ## A node read back has its own header -/

private theorem nat_beq_self_head : (n : Nat) → (n == n) = true
  | 0 => rfl
  | n + 1 => nat_beq_self_head n

private theorem listNat_beq_self_head : (xs : List Nat) → (xs == xs) = true
  | [] => rfl
  | x :: xs => by
    show (x == x && List.beq xs xs) = true
    rw [nat_beq_self_head x]
    exact listNat_beq_self_head xs

private theorem getLast?_snoc {α : Type} : (xs : List α) → (a : α) → (xs ++ [a]).getLast? = some a
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: xs, a => getLast?_snoc (y :: xs) a

private theorem take_all {α : Type} : (xs : List α) → {n : Nat} → xs.length ≤ n → xs.take n = xs
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | x :: xs, n + 1, h => congrArg (x :: ·) (take_all xs (Nat.le_of_succ_le_succ h))
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)

private theorem take_append_eq {α : Type} : (xs ys : List α) → {n : Nat} → xs.length = n →
    (xs ++ ys).take n = xs
  | [], _, _, h => by subst h; rfl
  | x :: xs, ys, n + 1, h => congrArg (x :: ·) (take_append_eq xs ys (Nat.succ.inj h))
  | _ :: _, _, 0, h => by cases h

theorem plainHead?_of_fits {op : KernelOp} {kids : List (Nat × Nat)}
    (fit : camFits (.opNode (.kernel op) kids 1 false) = true) :
    plainHead? op = some (camHead (.opNode (.kernel op) kids 1 false)) := by
  simp only [camFits, camWidthFits, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at fit
  obtain ⟨⟨⟨⟨nf, hf⟩, nk⟩, _⟩, hv, he⟩ := fit
  have len : op.valence.length = kids.length := by
    have h := congrArg List.length he
    rw [List.length_map] at h
    exact h
  have hall : (AuroraOp.kernel op).fields.all (fun n => decide (n < 18446744073709551616)) = true :=
    List.all_eq_true.mpr fun n hn => decide_eq_true (hf n hn)
  have hArity : op.valence.length ≤ 255 := len ▸ nk
  simp only [plainHead?, decide_eq_true nf, hall, hv, decide_eq_true hArity, Bool.and_self,
    ↓reduceIte]
  rw [len]
  rfl

/-- Reading a representable node back and taking the head of the term returns the
node's own header and the terms of its children. The hypothesis on the
children holds whenever each of them is itself the term of a representable
node: no such term is a nullary constructor outside the wire range. -/
theorem NodeAt.termHead {ts : Array ABT} {nd : AurmCamNode} {t : ABT} (h : NodeAt ts nd t)
    (fit : camFits nd = true)
    (kidsOk : ∀ e ∈ camKids nd, ∀ (key : Nat) (K : ScopedKids (KernelOp.Con key 0).valence),
      18446744073709551616 ≤ key → ts[e.2]? ≠ some (.node (.Con key 0) K)) :
    termHead? t = some (camHead nd) ∧
      (camKids nd).map (fun e => ts[e.2]?) = (hashedKids t).map some := by
  cases h with
  | var i =>
    have lt : i < 18446744073709551616 := camFits_bvar fit
    refine ⟨?_, rfl⟩
    dsimp only [termHead?]
    rw [if_pos lt]
    rfl
  | hid i =>
    have lt : i < 18446744073709551616 := camFits_bvar fit
    have hh : termHead? (hiddenVar i) = some (camHead (.bvar i true)) := by
      dsimp only [hiddenVar, termHead?, specialHead?, kidTerms]
      rw [if_neg (Nat.lt_irrefl UInt64.size)]
      dsimp only
      rw [if_pos ⟨rfl, rfl, lt⟩]
      rfl
    refine ⟨hh, ?_⟩
    rw [hiddenVar] at hh ⊢
    rw [hashedKids_node hh]
    rfl
  | plain op hk =>
    rename_i kids K
    have hp := plainHead?_of_fits fit
    have special : specialHead? op (kidTerms K) = none := by
      cases op with
      | Con tag n =>
        obtain ⟨_, hf, _, _, _⟩ := camFits_opNode fit
        have lt : tag < 18446744073709551616 :=
          hf tag (List.mem_cons_of_mem 5 List.mem_cons_self)
        dsimp only [specialHead?]
        rw [if_pos lt]
      | Cocase arms =>
        dsimp only [specialHead?]
        split
        · rename_i key hlast
          split
          · rfl
          · rename_i hge
            obtain ⟨last, hl, hm⟩ := Option.bind_eq_some_iff.mp hlast
            obtain ⟨K0, rfl⟩ := markerKey?_some hm
            obtain ⟨e, he, hts⟩ := hk.mem (mem_of_last hl)
            exact absurd hts (kidsOk e he key K0 (Nat.le_of_not_lt hge))
        · rfl
      | _ => rfl
    have hh : termHead? (.node op K) = some (camHead (.opNode (.kernel op) kids 1 false)) := by
      dsimp only [termHead?]
      rw [special]
      dsimp only
      exact hp
    refine ⟨hh, ?_⟩
    change List.map _ kids = _
    rw [hashedKids_node hh, hk.terms]
    have len : (kidTerms K).length ≤ (camHead (.opNode (.kernel op) kids 1 false)).arity := by
      rw [kidTerms_length]
      have h := congrArg List.length hk.scopes
      rw [List.length_map] at h
      exact Nat.le_of_eq h.symm
    rw [take_all _ len]
  | ext op kids w hid hp hk =>
    rename_i ks K
    obtain ⟨nf, hf, nk, hv, he⟩ := camFits_opNode fit
    have hks : ks = op.valence := hk.scopes.symm.trans he.symm
    subst hks
    have len : op.valence.length = kids.length := by
      have h := congrArg List.length he
      rw [List.length_map] at h
      exact h
    have nw : (op.fields.map Nat.toUInt64).length ≤ 257 := by
      rw [List.length_map]
      exact nf
    have big : ¬ opaqueKey (.opNode op kids w hid) < 18446744073709551616 := by
      rw [opaqueKey_eq]
      exact Nat.not_lt_of_le (keyOf_cons_ge _ _)
    have kw : keyWords 260 (opaqueKey (.opNode op kids w hid)) [] =
        some (w :: (if hid then 1 else 0) :: op.fields.map Nat.toUInt64) := by
      have h := keyWords_keyOf
        (w :: (if hid then 1 else 0) :: op.fields.map Nat.toUInt64).reverse 260 []
        (by
          simp only [List.length_reverse, List.length_cons]
          exact Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.succ_le_succ nw)))
      rw [List.reverse_reverse, List.append_nil] at h
      rw [opaqueKey_eq]
      exact h
    have hpl : (plainOp? (.opNode op [] w hid)).isNone = true := by
      rw [← plainOp?_kids op kids w hid, hp]
      rfl
    have hx : extHead? (opaqueKey (.opNode op kids w hid)) (op.valence ++ [0]) =
        some (camHead (.opNode op kids w hid)) := by
      have hArity : op.valence.length ≤ 255 := len ▸ nk
      have hHid : (if (if hid then (1 : UInt64) else 0) = 0 then some false
          else if (if hid then (1 : UInt64) else 0) = 1 then some true else none) = some hid := by
        cases hid <;> rfl
      unfold extHead?
      rw [kw]
      dsimp only
      rw [hHid, opOfWords_fields op hf hv]
      dsimp only
      rw [hpl, listNat_beq_self_head (op.valence ++ [0]), decide_eq_true nw, decide_eq_true hArity]
      dsimp only [Bool.and]
      rw [if_pos rfl, len]
      rfl
    have km : @kidTerms (KernelOp.Cocase (op.valence ++ [0])).valence
        (appendMarker (opaqueKey (.opNode op kids w hid)) K) =
        kidTerms K ++ [.node (.Con (opaqueKey (.opNode op kids w hid)) 0) .nil] :=
      kidTerms_appendMarker _ K
    have hh : termHead? (.node (.Cocase (op.valence ++ [0]))
        (appendMarker (opaqueKey (.opNode op kids w hid)) K)) =
        some (camHead (.opNode op kids w hid)) := by
      have mk : markerKey? (.node (.Con (opaqueKey (.opNode op kids w hid)) 0) .nil) =
          some (opaqueKey (.opNode op kids w hid)) := rfl
      dsimp only [termHead?, specialHead?]
      rw [km, getLast?_snoc]
      dsimp only [Option.bind]
      rw [mk]
      dsimp only
      rw [if_neg big, hx]
    refine ⟨hh, ?_⟩
    change List.map _ kids = _
    rw [hashedKids_node hh, km, hk.terms]
    have take : (kidTerms K ++ [ABT.node (.Con (opaqueKey (.opNode op kids w hid)) 0) .nil]).take
        (camHead (.opNode op kids w hid)).arity = kidTerms K :=
      take_append_eq _ _ (by rw [kidTerms_length]; exact len)
    rw [take]

/-! ## A term is determined by its header and child terms -/

theorem plainHead?_some {op : KernelOp} {hd : WireHead} (h : plainHead? op = some hd) :
    (∀ n ∈ (AuroraOp.kernel op).fields, n < 18446744073709551616) ∧
    camArityFits (.kernel op) = true ∧
    (AuroraOp.kernel op).fields.length ≤ 257 ∧ op.valence.length ≤ 255 ∧
    hd = ⟨(AuroraOp.kernel op).fields.map Nat.toUInt64, 1, false, op.valence.length⟩ := by
  unfold plainHead? at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at c
    cases h
    exact ⟨c.1.1.2, c.1.2, c.1.1.1, c.2, rfl⟩
  · cases h

theorem extHead?_some {key : Nat} {arms : List Nat} {hd : WireHead}
    (h : extHead? key arms = some hd) :
    ∃ op, keyWords 260 key [] = some (hd.weight :: (if hd.hidden then 1 else 0) :: hd.words) ∧
      opOfWords hd.words = some op ∧ plainOp? (.opNode op [] hd.weight hd.hidden) = none ∧
      arms = op.valence ++ [0] ∧ hd.arity = op.valence.length ∧
      hd.words.length ≤ 257 ∧ hd.arity ≤ 255 := by
  unfold extHead? at h
  split at h
  · rename_i w hw words kw
    split at h
    · rename_i hid op hbit hop
      split at h
      · rename_i c
        simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
          beq_iff_eq] at c
        cases h
        have bit : hw = if hid then 1 else 0 := by
          split at hbit
          · rename_i z
            cases hbit
            exact z
          · split at hbit
            · rename_i o
              cases hbit
              exact o
            · cases hbit
        refine ⟨op, ?_, hop, c.1.1.1, c.1.1.2, rfl, c.1.2, c.2⟩
        rw [kw, bit]
      · cases h
    · cases h
  · cases h

theorem specialHead?_some {op : KernelOp} {kl : List ABT} {hd : WireHead}
    (h : specialHead? op kl = some (some hd)) :
    (∃ i, op = .Con 18446744073709551616 1 ∧ kl = [.bvar i] ∧ i < 18446744073709551616 ∧
      hd = varHead i true) ∨
    (∃ arms key K0, op = .Cocase arms ∧ kl.getLast? = some (.node (.Con key 0) K0) ∧
      18446744073709551616 ≤ key ∧ extHead? key arms = some hd) := by
  cases op with
  | Con tag n =>
    simp only [specialHead?] at h
    split at h
    · cases h
    · simp only [Option.some.injEq] at h
      split at h
      · rename_i i
        split at h
        · rename_i c
          obtain ⟨rfl, rfl, lt⟩ := c
          exact .inl ⟨i, rfl, rfl, lt, (Option.some.inj h).symm⟩
        · cases h
      · cases h
  | Cocase arms =>
    simp only [specialHead?] at h
    split at h
    · rename_i key hl
      split at h
      · cases h
      · rename_i ge
        obtain ⟨last, hlast, hm⟩ := Option.bind_eq_some_iff.mp hl
        obtain ⟨K0, rfl⟩ := markerKey?_some hm
        exact .inr ⟨arms, key, K0, rfl, hlast, Nat.le_of_not_lt ge, Option.some.inj h⟩
    · cases h
  | _ => simp only [specialHead?] at h; cases h

/-- The four ways a term has a header. -/
inductive HeadView (hd : WireHead) : ABT → Prop where
  | var (i : Nat) : i < 18446744073709551616 → hd = varHead i false → HeadView hd (.bvar i)
  | hid (i : Nat) (K : ScopedKids (KernelOp.Con 18446744073709551616 1).valence) :
      kidTerms K = [.bvar i] → i < 18446744073709551616 → hd = varHead i true →
      HeadView hd (.node (.Con 18446744073709551616 1) K)
  | ext (arms : List Nat) (key : Nat) (K0 : ScopedKids (KernelOp.Con key 0).valence)
      (K : ScopedKids (KernelOp.Cocase arms).valence) :
      (kidTerms K).getLast? = some (.node (.Con key 0) K0) → extHead? key arms = some hd →
      HeadView hd (.node (.Cocase arms) K)
  | plain (op : KernelOp) (K : ScopedKids op.valence) : plainHead? op = some hd →
      HeadView hd (.node op K)

theorem termHead?_view {t : ABT} {hd : WireHead} (h : termHead? t = some hd) : HeadView hd t := by
  cases t with
  | bvar i =>
    simp only [termHead?] at h
    split at h
    · rename_i lt
      exact .var i lt (Option.some.inj h).symm
    · cases h
  | node op K =>
    simp only [termHead?] at h
    generalize hkl : kidTerms K = kl at h
    split at h
    · rename_i special hs
      subst h
      rcases specialHead?_some hs with ⟨i, rfl, rfl, lt, rfl⟩ | ⟨arms, key, K0, rfl, hl, _, hx⟩
      · exact .hid i K hkl lt rfl
      · exact .ext arms key K0 K (hkl ▸ hl) hx
    · exact .plain op K h

/-- A nullary constructor outside the wire range is the term of no node. -/
theorem termHead?_marker {key : Nat} (K : ScopedKids (KernelOp.Con key 0).valence)
    (big : 18446744073709551616 ≤ key) : termHead? (.node (.Con key 0) K) = none := by
  have nlt : ¬ key < 18446744073709551616 := Nat.not_lt_of_ge big
  simp only [termHead?, specialHead?, nlt, ↓reduceIte]
  split <;> simp

/-- A header found for a term fits the frame, and counts the hashed children. -/
theorem termHead?_bounds {t : ABT} {hd : WireHead} (h : termHead? t = some hd) :
    hd.words.length ≤ 257 ∧ hd.arity ≤ 255 ∧ (hashedKids t).length = hd.arity := by
  have v := termHead?_view h
  cases v with
  | var i _ e =>
    subst e
    exact ⟨by simp [varHead], by simp [varHead], rfl⟩
  | hid i K _ _ e =>
    subst e
    refine ⟨by simp [varHead], by simp [varHead], ?_⟩
    rw [hashedKids_node h]
    rfl
  | ext arms key K0 K _ hx =>
    obtain ⟨op, _, _, _, ha, har, nw, na⟩ := extHead?_some hx
    refine ⟨nw, na, ?_⟩
    rw [hashedKids_node h, List.length_take, kidTerms_length]
    subst ha
    change min hd.arity (op.valence ++ [0]).length = hd.arity
    rw [List.length_append, har]
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  | plain op K hp =>
    obtain ⟨_, _, nf, nv, e⟩ := plainHead?_some hp
    subst e
    refine ⟨by rw [List.length_map]; exact nf, nv, ?_⟩
    rw [hashedKids_node h, List.length_take, kidTerms_length]
    exact Nat.min_self _

private theorem varHead_inj {i j : Nat} {a b : Bool} (hi : i < 18446744073709551616)
    (hj : j < 18446744073709551616) (h : varHead i a = varHead j b) : i = j ∧ a = b := by
  have hw := congrArg WireHead.words h
  have hh := congrArg WireHead.hidden h
  simp only [varHead, List.cons.injEq, and_true, true_and] at hw
  have t := congrArg UInt64.toNat hw
  have l : i.toUInt64.toNat = i := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hi)
  have r : j.toUInt64.toNat = j := UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt hj)
  rw [l, r] at t
  exact ⟨t, hh⟩

private theorem var_not_ext {i : Nat} {b : Bool} {key : Nat} {arms : List Nat}
    (h : extHead? key arms = some (varHead i b)) : False := by
  obtain ⟨op, _, hop, _⟩ := extHead?_some h
  rw [varHead, opOfWords_var] at hop
  cases hop

private theorem plain_words {op : KernelOp} {hd : WireHead} (h : plainHead? op = some hd) :
    opOfWords hd.words = some (.kernel op) ∧ hd.weight = 1 ∧ hd.hidden = false ∧
      hd.arity = op.valence.length := by
  obtain ⟨hf, hv, _, _, rfl⟩ := plainHead?_some h
  exact ⟨opOfWords_fields _ hf hv, rfl, rfl, rfl⟩

private theorem var_not_plain {i : Nat} {b : Bool} {op : KernelOp}
    (h : plainHead? op = some (varHead i b)) : False := by
  have hop := (plain_words h).1
  rw [varHead, opOfWords_var] at hop
  cases hop

private theorem ext_not_plain {key : Nat} {arms : List Nat} {op : KernelOp} {hd : WireHead}
    (hx : extHead? key arms = some hd) (hp : plainHead? op = some hd) : False := by
  obtain ⟨eop, _, hop, hnone, _⟩ := extHead?_some hx
  obtain ⟨hop', hw, hh, _⟩ := plain_words hp
  cases Option.some.inj (hop.symm.trans hop')
  rw [hw, hh] at hnone
  simp only [plainOp?, and_self, ↓reduceIte] at hnone
  cases hnone

/-- A term that has a header is determined by it and by the terms of the
children that header counts. -/
theorem termHead?_inj {s t : ABT} {hd : WireHead} (hs : termHead? s = some hd)
    (ht : termHead? t = some hd) (kids : hashedKids s = hashedKids t) : s = t := by
  have vs := termHead?_view hs
  have vt := termHead?_view ht
  cases vs with
  | var i li ei =>
    cases vt with
    | var j lj ej => rw [(varHead_inj li lj (ei.symm.trans ej)).1]
    | hid j K _ lj ej => exact absurd (varHead_inj li lj (ei.symm.trans ej)).2 (by decide)
    | ext arms key K0 K _ hx => exact (var_not_ext (ei ▸ hx)).elim
    | plain op K hp => exact (var_not_plain (ei ▸ hp)).elim
  | hid i K ki li ei =>
    cases vt with
    | var j lj ej => exact absurd (varHead_inj li lj (ei.symm.trans ej)).2 (by decide)
    | hid j K' kj lj ej =>
      have same := (varHead_inj li lj (ei.symm.trans ej)).1
      subst same
      rw [kidTerms_inj K K' (ki.trans kj.symm)]
    | ext arms key K0 K' _ hx => exact (var_not_ext (ei ▸ hx)).elim
    | plain op K' hp => exact (var_not_plain (ei ▸ hp)).elim
  | ext arms key K0 K hl hx =>
    cases vt with
    | var j lj ej => exact (var_not_ext (ej ▸ hx)).elim
    | hid j K' _ lj ej => exact (var_not_ext (ej ▸ hx)).elim
    | ext arms' key' K0' K' hl' hx' =>
      obtain ⟨op, kw, hop, _, ha, har, _, _⟩ := extHead?_some hx
      obtain ⟨op', kw', hop', _, ha', _, _, _⟩ := extHead?_some hx'
      cases Option.some.inj (hop.symm.trans hop')
      subst ha
      subst ha'
      obtain ⟨xs, hxs, hkey⟩ := keyOf_keyWords _ _ _ _ kw
      obtain ⟨xs', hxs', hkey'⟩ := keyOf_keyWords _ _ _ _ kw'
      rw [List.append_nil] at hxs hxs'
      have samekey : key = key' := by rw [← hkey, ← hkey', ← hxs, ← hxs']
      subst samekey
      have nil : ∀ (Z : ScopedKids (KernelOp.Con key 0).valence), kidTerms Z = [] := fun Z =>
        List.eq_nil_of_length_eq_zero (by rw [kidTerms_length]; rfl)
      have last : K0 = K0' := kidTerms_inj K0 K0' ((nil K0).trans (nil K0').symm)
      subst last
      rw [hashedKids_node hs, hashedKids_node ht] at kids
      have len : ∀ (Z : ScopedKids (KernelOp.Cocase (op.valence ++ [0])).valence),
          (kidTerms Z).length = hd.arity + 1 := fun Z => by
        rw [kidTerms_length, har]
        exact List.length_append
      have all : kidTerms K = kidTerms K' := by
        rw [split_last _ _ _ (len K) hl, split_last _ _ _ (len K') hl', kids]
      rw [kidTerms_inj K K' all]
    | plain op K' hp => exact (ext_not_plain hx hp).elim
  | plain op K hp =>
    cases vt with
    | var j lj ej => exact (var_not_plain (ej ▸ hp)).elim
    | hid j K' _ lj ej => exact (var_not_plain (ej ▸ hp)).elim
    | ext arms key K0 K' _ hx => exact (ext_not_plain hx hp).elim
    | plain op' K' hp' =>
      obtain ⟨hop, _, _, har⟩ := plain_words hp
      obtain ⟨hop', _, _, _⟩ := plain_words hp'
      cases Option.some.inj (hop.symm.trans hop')
      rw [hashedKids_node hs, hashedKids_node ht] at kids
      have len : ∀ (Z : ScopedKids op.valence), (kidTerms Z).take hd.arity = kidTerms Z := fun Z =>
        List.take_of_length_le (by rw [kidTerms_length, har]; exact Nat.le_refl _)
      rw [len K, len K'] at kids
      rw [kidTerms_inj K K' kids]

end Aurora.MicroKernel.AuroracMicro

end
