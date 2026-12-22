module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Lithium.ZkBook.R1Constraints
public import Aurora.Core.ABTAndCAM.Intern

/-! # Arena structure as rank-one rows

The private wires carry `nodes` arena nodes. Each node is a one-hot shape
selector over a public table, one bounded payload and three child handles.
A shape fixes the operator up to its payload and therefore its valence,
so the binder counts of the children are a function of the selector and
are not carried separately. The rows force, for every node: a valid
selector, a zero payload when the shape has none, zero handles in the
unused child slots, and every used handle strictly below the node's own
index. For every pair of nodes they force distinct encodings.

The table covers variables and the kernel operators with at most three
children and one numeric field, at weight one and without the hidden
flag. `ElimPos`, `Cocase` and the machine operators carry lists and are
not in the table.

`arena_sound` concludes `checkHomoiconicArenaValid` for the arena obtained
by interning the decoded nodes in order, whose node array is exactly the
decoded nodes. Summaries, digests and the bucket index are functions of
the node array and are recomputed by the interner, not carried in wires.
-/

set_option autoImplicit false

public section

namespace Aurora.Lithium.ZkCircuit

open Aurora.Core Aurora.Core.ABT
open Aurora.Exec.FieldsSoA
open Aurora.Proof.ProvableCircuit

/-! ## The shape table -/

inductive Ar where
  | a0 | a1 | a2 | a3
  deriving DecidableEq, Repr

@[expose] def Ar.n : Ar → Nat
  | .a0 => 0 | .a1 => 1 | .a2 => 2 | .a3 => 3

@[expose] def Ar.of? : Nat → Option Ar
  | 0 => some .a0 | 1 => some .a1 | 2 => some .a2 | 3 => some .a3 | _ => none

inductive Ar3 where
  | b0 | b1 | b2
  deriving DecidableEq, Repr

@[expose] def Ar3.n : Ar3 → Nat
  | .b0 => 0 | .b1 => 1 | .b2 => 2

@[expose] def Ar3.of? : Nat → Option Ar3
  | 0 => some .b0 | 1 => some .b1 | 2 => some .b2 | _ => none

/-- A node shape: everything about a node except its payload and handles. -/
inductive Sh where
  | bvar (hid : Bool)
  | univ (ghost : Bool)
  | hom
  | coh (n : Ar)
  | data (n : Ar)
  | con (n : Ar)
  | codata (n : Ar)
  | obs (n : Ar3)
  | isect (f : IsectForm)
  | shift (a : ShiftAdj)
  | cut (pol : SysDPolarity)
  | const (isSealed : Bool) (mode : AuroraMode)
  | lit
  | bin (b : BinPrim64)
  | certCut
  deriving DecidableEq, Repr

namespace Sh

@[expose] def var? : Sh → Option Bool
  | .bvar hid => some hid
  | _ => none

/-- Operator of a shape at payload `p`. Unused for variables. -/
@[expose] def op (sh : Sh) (p : Nat) : AuroraOp :=
  match sh with
  | .bvar _ => .kernel .Hom
  | .univ g => .kernel (.Univ p g)
  | .hom => .kernel .Hom
  | .coh n => .kernel (.Coh n.n)
  | .data n => .kernel (.Data p n.n)
  | .con n => .kernel (.Con p n.n)
  | .codata n => .kernel (.Codata p n.n)
  | .obs n => .kernel (.Obs p n.n)
  | .isect f => .kernel (.Isect f)
  | .shift a => .kernel (.Shift a)
  | .cut pol => .kernel (.Cut pol)
  | .const s m => .kernel (.Const ⟨p, s, m⟩)
  | .lit => .kernel (.Prim64 (.lit (UInt64.ofNat p)))
  | .bin b => .kernel (.Prim64 (.bin b))
  | .certCut => .kernel (.CertCut p)

/-- Whether the payload is part of the node. -/
@[expose] def uses : Sh → Bool
  | .bvar _ | .univ _ | .data _ | .con _ | .codata _ | .obs _ | .const _ _ | .lit | .certCut => true
  | .hom | .coh _ | .isect _ | .shift _ | .cut _ | .bin _ => false

/-- Binder counts of the children. -/
@[expose] def valence (sh : Sh) : List Nat :=
  match sh.var? with
  | some _ => []
  | none => (sh.op 0).valence

@[expose] def node (sh : Sh) (p : Nat) (hs : List Nat) : ArenaNode24 :=
  match sh.var? with
  | some hid => .bvar p hid
  | none => .opNode (sh.op p) (sh.valence.zip hs) 1 false

/-- Position in the public table. -/
@[expose] def code : Sh → Nat
  | .bvar false => 0
  | .bvar true => 1
  | .univ false => 2
  | .univ true => 3
  | .hom => 4
  | .coh .a0 => 5
  | .coh .a1 => 6
  | .coh .a2 => 7
  | .coh .a3 => 8
  | .data .a0 => 9
  | .data .a1 => 10
  | .data .a2 => 11
  | .data .a3 => 12
  | .con .a0 => 13
  | .con .a1 => 14
  | .con .a2 => 15
  | .con .a3 => 16
  | .codata .a0 => 17
  | .codata .a1 => 18
  | .codata .a2 => 19
  | .codata .a3 => 20
  | .obs .b0 => 21
  | .obs .b1 => 22
  | .obs .b2 => 23
  | .isect .ty => 24
  | .isect .ipair => 25
  | .isect .iprojL => 26
  | .isect .iprojR => 27
  | .shift .downPos => 28
  | .shift .upNeg => 29
  | .shift .downNeed => 30
  | .shift .upConeed => 31
  | .shift .upM0L => 32
  | .shift .downM0L => 33
  | .shift .upM0K => 34
  | .shift .downM0K => 35
  | .shift .upGM0 => 36
  | .shift .boxDeLaM => 37
  | .cut .pos => 38
  | .cut .neg => 39
  | .cut .need => 40
  | .cut .coneed => 41
  | .const false .L => 42
  | .const false .K => 43
  | .const false .M0 => 44
  | .const false .G => 45
  | .const true .L => 46
  | .const true .K => 47
  | .const true .M0 => 48
  | .const true .G => 49
  | .lit => 50
  | .bin .add => 51
  | .bin .sub => 52
  | .bin .mul => 53
  | .bin .bitXor => 54
  | .bin .bitAnd => 55
  | .certCut => 56

theorem valence_ok (sh : Sh) (p : Nat) (h : sh.var? = none) :
    (sh.op p).valence = sh.valence := by
  cases sh <;> first | rfl | cases h

theorem valence_len (sh : Sh) : sh.valence.length ≤ 3 := by
  cases sh with
  | bvar hid => exact Nat.le_of_ble_eq_true rfl
  | univ g => exact Nat.le_of_ble_eq_true rfl
  | hom => exact Nat.le_of_ble_eq_true rfl
  | coh n => cases n <;> exact Nat.le_of_ble_eq_true rfl
  | data n => cases n <;> exact Nat.le_of_ble_eq_true rfl
  | con n => cases n <;> exact Nat.le_of_ble_eq_true rfl
  | codata n => cases n <;> exact Nat.le_of_ble_eq_true rfl
  | obs n => cases n <;> exact Nat.le_of_ble_eq_true rfl
  | isect f => cases f <;> exact Nat.le_of_ble_eq_true rfl
  | shift a => exact Nat.le_of_ble_eq_true rfl
  | cut pol => exact Nat.le_of_ble_eq_true rfl
  | const s m => exact Nat.le_of_ble_eq_true rfl
  | lit => exact Nat.le_of_ble_eq_true rfl
  | bin b => exact Nat.le_of_ble_eq_true rfl
  | certCut => exact Nat.le_of_ble_eq_true rfl

theorem code_lt (sh : Sh) : sh.code < 57 := by
  cases sh with
  | bvar hid => cases hid <;> decide
  | univ g => cases g <;> decide
  | hom => decide
  | coh n => cases n <;> decide
  | data n => cases n <;> decide
  | con n => cases n <;> decide
  | codata n => cases n <;> decide
  | obs n => cases n <;> decide
  | isect f => cases f <;> decide
  | shift a => cases a <;> decide
  | cut pol => cases pol <;> decide
  | const s m => cases s <;> cases m <;> decide
  | lit => decide
  | bin b => cases b <;> decide
  | certCut => decide

end Sh

@[expose] def numShapes : Nat := 57

/-- The public table. -/
@[expose] def shAt : Nat → Sh
  | 0 => .bvar false
  | 1 => .bvar true
  | 2 => .univ false
  | 3 => .univ true
  | 4 => .hom
  | 5 => .coh .a0
  | 6 => .coh .a1
  | 7 => .coh .a2
  | 8 => .coh .a3
  | 9 => .data .a0
  | 10 => .data .a1
  | 11 => .data .a2
  | 12 => .data .a3
  | 13 => .con .a0
  | 14 => .con .a1
  | 15 => .con .a2
  | 16 => .con .a3
  | 17 => .codata .a0
  | 18 => .codata .a1
  | 19 => .codata .a2
  | 20 => .codata .a3
  | 21 => .obs .b0
  | 22 => .obs .b1
  | 23 => .obs .b2
  | 24 => .isect .ty
  | 25 => .isect .ipair
  | 26 => .isect .iprojL
  | 27 => .isect .iprojR
  | 28 => .shift .downPos
  | 29 => .shift .upNeg
  | 30 => .shift .downNeed
  | 31 => .shift .upConeed
  | 32 => .shift .upM0L
  | 33 => .shift .downM0L
  | 34 => .shift .upM0K
  | 35 => .shift .downM0K
  | 36 => .shift .upGM0
  | 37 => .shift .boxDeLaM
  | 38 => .cut .pos
  | 39 => .cut .neg
  | 40 => .cut .need
  | 41 => .cut .coneed
  | 42 => .const false .L
  | 43 => .const false .K
  | 44 => .const false .M0
  | 45 => .const false .G
  | 46 => .const true .L
  | 47 => .const true .K
  | 48 => .const true .M0
  | 49 => .const true .G
  | 50 => .lit
  | 51 => .bin .add
  | 52 => .bin .sub
  | 53 => .bin .mul
  | 54 => .bin .bitXor
  | 55 => .bin .bitAnd
  | 56 => .certCut
  | _ => .hom

theorem shAt_code (sh : Sh) : shAt sh.code = sh := by
  cases sh with
  | bvar hid => cases hid <;> rfl
  | univ g => cases g <;> rfl
  | hom => rfl
  | coh n => cases n <;> rfl
  | data n => cases n <;> rfl
  | con n => cases n <;> rfl
  | codata n => cases n <;> rfl
  | obs n => cases n <;> rfl
  | isect f => cases f <;> rfl
  | shift a => cases a <;> rfl
  | cut pol => cases pol <;> rfl
  | const s m => cases s <;> cases m <;> rfl
  | lit => rfl
  | bin b => cases b <;> rfl
  | certCut => rfl

theorem code_shAt : ∀ t, t < numShapes → (shAt t).code = t := by decide

theorem shAt_inj {a b : Nat} (ha : a < numShapes) (hb : b < numShapes) (h : shAt a = shAt b) :
    a = b := by
  rw [← code_shAt a ha, ← code_shAt b hb, h]

/-- Shape and payload of a node in the table's fragment. -/
@[expose] def kernelShape : KernelOp → Option (Sh × Nat)
  | .Univ n g => some (.univ g, n)
  | .Hom => some (.hom, 0)
  | .Coh n => (Ar.of? n).map fun a => (.coh a, 0)
  | .Data d n => (Ar.of? n).map fun a => (.data a, d)
  | .Con t n => (Ar.of? n).map fun a => (.con a, t)
  | .Codata d n => (Ar.of? n).map fun a => (.codata a, d)
  | .Obs s n => (Ar3.of? n).map fun a => (.obs a, s)
  | .Isect f => some (.isect f, 0)
  | .Shift a => some (.shift a, 0)
  | .Cut pol => some (.cut pol, 0)
  | .Const s => some (.const s.isSealed s.mode, s.id)
  | .Prim64 (.lit w) => some (.lit, w.toNat)
  | .Prim64 (.bin b) => some (.bin b, 0)
  | .CertCut j => some (.certCut, j)
  | .ElimPos _ _ => none
  | .Cocase _ => none

@[expose] def shapeOf : ArenaNode24 → Option (Sh × Nat)
  | .bvar i hid => some (.bvar hid, i)
  | .opNode (.kernel k) _ w hid => if w = 1 ∧ hid = false then kernelShape k else none
  | .opNode _ _ _ _ => none

/-- The table is injective on shapes and on the payloads that count. -/
theorem shapeOf_node (sh : Sh) (p : Nat) (hs : List Nat) (hp : p < UInt64.size) :
    shapeOf (sh.node p hs) = some (sh, if sh.uses then p else 0) := by
  cases sh with
  | bvar hid => rfl
  | univ g => rfl
  | hom => rfl
  | coh n => cases n <;> rfl
  | data n => cases n <;> rfl
  | con n => cases n <;> rfl
  | codata n => cases n <;> rfl
  | obs n => cases n <;> rfl
  | isect f => rfl
  | shift a => rfl
  | cut pol => rfl
  | const s m => rfl
  | lit =>
    show some (Sh.lit, (UInt64.ofNat p).toNat) = some (Sh.lit, p)
    rw [UInt64.toNat_ofNat_of_lt' hp]
  | bin b => rfl
  | certCut => rfl

/-! ## Shapes and scopes -/

private theorem zip_snd_lt : ∀ (val hs : List Nat) (i : Nat),
    (∀ j, j < val.length → ∀ x, hs[j]? = some x → x < i) → ∀ q ∈ val.zip hs, q.2 < i
  | [], _, _, _, q, hq => by simp at hq
  | _ :: _, [], _, _, q, hq => by simp at hq
  | v :: vs, x :: xs, i, h, q, hq => by
    rw [List.zip_cons_cons] at hq
    rcases List.mem_cons.mp hq with rfl | tl
    · exact h 0 (Nat.succ_pos _) x rfl
    · exact zip_snd_lt vs xs i (fun j hj y hy => h (j+1) (Nat.succ_lt_succ hj) y hy) q tl

theorem Sh.node_scoped (sh : Sh) (p : Nat) (hs : List Nat) (i : Nat)
    (len : sh.valence.length ≤ hs.length)
    (h : ∀ j, j < sh.valence.length → ∀ x, hs[j]? = some x → x < i) :
    HomoiconicArena.ScopedBelow i (sh.node p hs) := by
  unfold Sh.node
  cases e : sh.var? with
  | some hid => exact True.intro
  | none =>
    exact ⟨(List.map_fst_zip len).trans (Sh.valence_ok sh p e).symm, zip_snd_lt _ _ _ h⟩

private theorem zip3_inj (val : List Nat) (a0 a1 a2 b0 b1 b2 : Nat)
    (h : val.zip [a0, a1, a2] = val.zip [b0, b1, b2]) :
    (0 < val.length → a0 = b0) ∧ (1 < val.length → a1 = b1) ∧ (2 < val.length → a2 = b2) := by
  match val, h with
  | [], _ =>
    exact ⟨fun l => absurd l (by simp), fun l => absurd l (by simp), fun l => absurd l (by simp)⟩
  | [_], h =>
    simp at h
    exact ⟨fun _ => h, fun l => absurd l (by simp), fun l => absurd l (by simp)⟩
  | [_, _], h =>
    simp at h
    exact ⟨fun _ => h.1, fun _ => h.2, fun l => absurd l (by simp)⟩
  | _ :: _ :: _ :: _, h =>
    simp at h
    exact ⟨fun _ => h.1, fun _ => h.2.1, fun _ => h.2.2⟩

theorem Sh.node_inj (sh : Sh) (p p' a0 a1 a2 b0 b1 b2 : Nat)
    (h : sh.node p [a0, a1, a2] = sh.node p' [b0, b1, b2]) :
    (0 < sh.valence.length → a0 = b0) ∧ (1 < sh.valence.length → a1 = b1) ∧
      (2 < sh.valence.length → a2 = b2) := by
  cases e : sh.var? with
  | some hid =>
    have v : sh.valence = [] := by simp only [Sh.valence, e]
    rw [v]
    exact ⟨fun l => absurd l (by simp), fun l => absurd l (by simp), fun l => absurd l (by simp)⟩
  | none =>
    simp only [Sh.node, e] at h
    injection h with _ kids
    exact zip3_inj _ _ _ _ _ _ _ kids

/-! ## Interning a list of nodes -/

/-- The arena whose caches are computed from the nodes in order. -/
@[expose] def internAll (ns : List ArenaNode24) : HomoiconicArena :=
  ns.foldl (fun A nd => (A.internNode24 nd).1) HomoiconicArena.empty

theorem internFold_valid : ∀ (rest : List ArenaNode24) (A : HomoiconicArena), A.Valid →
    (∀ k nd, rest[k]? = some nd → HomoiconicArena.ScopedBelow (A.nodes.size + k) nd) →
    (∀ nd ∈ rest, nd ∉ A.nodes) → rest.Nodup → A.nodes.size + rest.length < 2147483648 →
    (rest.foldl (fun A nd => (A.internNode24 nd).1) A).nodes.toList = A.nodes.toList ++ rest ∧
    (rest.foldl (fun A nd => (A.internNode24 nd).1) A).Valid
  | [], _, v, _, _, _, _ => ⟨(List.append_nil _).symm, v⟩
  | nd :: rest, A, v, sc, fresh, nodup, cap => by
    have closed : HomoiconicArena.NodeClosedIn A nd := sc 0 nd rfl
    have capA : A.nodes.size + 1 < 2147483648 := by
      simp only [List.length_cons] at cap
      omega
    have spec := HomoiconicArena.internNode24_spec A v nd closed capA
    have nodes := HomoiconicArena.internNode24_nodes_of_fresh A nd (fresh nd List.mem_cons_self)
    obtain ⟨ndNot, restNodup⟩ := List.nodup_cons.mp nodup
    have sc' : ∀ k nd', rest[k]? = some nd' →
        HomoiconicArena.ScopedBelow ((A.internNode24 nd).1.nodes.size + k) nd' := by
      intro k nd' hk
      have e : (A.internNode24 nd).1.nodes.size + k = A.nodes.size + (k + 1) := by
        rw [nodes, Array.size_push]
        omega
      rw [e]
      exact sc (k+1) nd' hk
    have fresh' : ∀ nd' ∈ rest, nd' ∉ (A.internNode24 nd).1.nodes := by
      intro nd' m
      rw [nodes, Array.mem_push]
      rintro (old | same)
      · exact fresh nd' (List.mem_cons_of_mem _ m) old
      · exact ndNot (same ▸ m)
    have cap' : (A.internNode24 nd).1.nodes.size + rest.length < 2147483648 := by
      rw [nodes, Array.size_push]
      simp only [List.length_cons] at cap
      omega
    have ih := internFold_valid rest (A.internNode24 nd).1 spec.1 sc' fresh' restNodup cap'
    refine ⟨?_, ih.2⟩
    show (rest.foldl (fun A nd => (A.internNode24 nd).1) (A.internNode24 nd).1).nodes.toList =
      A.nodes.toList ++ nd :: rest
    rw [ih.1, nodes, Array.toList_push, List.append_assoc, List.singleton_append]

theorem internAll_valid (ns : List ArenaNode24) (cap : ns.length < 2147483648)
    (below : ∀ k nd, ns[k]? = some nd → HomoiconicArena.ScopedBelow k nd) (nodup : ns.Nodup) :
    (internAll ns).nodes.toList = ns ∧ (internAll ns).Valid := by
  have h := internFold_valid ns HomoiconicArena.empty HomoiconicArena.empty_valid
    (fun k nd hk => by
      rw [show HomoiconicArena.empty.nodes.size + k = k from Nat.zero_add k]
      exact below k nd hk)
    (fun nd _ => Array.not_mem_empty nd) nodup
    (by
      rw [show HomoiconicArena.empty.nodes.size + ns.length = ns.length from Nat.zero_add _]
      exact cap)
  exact ⟨h.1, h.2⟩

private theorem getElem?_map_range {α : Type} (n : Nat) (f : Nat → α) (k : Nat) (x : α)
    (h : ((List.range n).map f)[k]? = some x) : k < n ∧ x = f k := by
  rw [List.getElem?_map] at h
  by_cases lt : k < n
  · rw [List.getElem?_range lt, Option.map_some] at h
    exact ⟨lt, (Option.some.inj h).symm⟩
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)] at h
    cases h

private theorem nodup_map_range {α : Type} (n : Nat) (f : Nat → α)
    (h : ∀ i j, i < j → j < n → f i ≠ f j) : ((List.range n).map f).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]
    refine ⟨ih (fun i j ij jn => h i j ij (Nat.lt_succ_of_lt jn)), by simp, ?_⟩
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_singleton.mp hb]
    exact h i n (List.mem_range.mp hi) (Nat.lt_succ_self n)

/-! ## Layout and rows -/

/-- Public size bounds: node count, handle bits and payload bits. -/
structure ArenaBounds where
  nodes : Nat
  hbits : Nat
  pbits : Nat
  deriving Repr, DecidableEq

namespace ArenaBounds

variable (A : ArenaBounds)

/-- Boolean wires of one node: selector, payload and three handles. -/
@[expose] def bitW : Nat := numShapes + A.pbits + 3 * A.hbits
@[expose] def nodeW : Nat := A.bitW + 1 + 3 * A.hbits + 2
@[expose] def wires : Nat := A.nodes * A.nodeW + A.nodes * A.nodes

/-- A node's bits fit one field element, payloads fit a word, handles
address every node and the node count is below the arena capacity. -/
@[expose] def Ok : Prop :=
  A.bitW ≤ 192 ∧ A.pbits ≤ 64 ∧ 0 < A.hbits ∧ A.hbits ≤ 30 ∧ A.nodes ≤ 2 ^ A.hbits

/-- Full 64-bit payloads leave room for handles of up to 23 bits. -/
theorem ok_word (n h : Nat) (pos : 0 < h) (cap : h ≤ 23) (fits : n ≤ 2 ^ h) :
    Ok ⟨n, h, 64⟩ := by
  refine ⟨?_, Nat.le_refl _, pos, Nat.le_trans cap (by decide), fits⟩
  show 57 + 64 + 3 * h ≤ 192
  omega

@[expose] def sel (o i t : Nat) : Nat := o + i * A.nodeW + t
@[expose] def pay (o i k : Nat) : Nat := o + i * A.nodeW + numShapes + k
@[expose] def hnd (o i j k : Nat) : Nat := o + i * A.nodeW + numShapes + A.pbits + j * A.hbits + k
/-- Index wire of the selector. -/
@[expose] def shp (o i : Nat) : Nat := o + i * A.nodeW + A.bitW
/-- Carries of the comparison of handle `j` with the node index. -/
@[expose] def lt (o i j k : Nat) : Nat := o + i * A.nodeW + A.bitW + 1 + j * A.hbits + k
/-- Selector and payload as one word. -/
@[expose] def hd (o i : Nat) : Nat := o + i * A.nodeW + A.bitW + 1 + 3 * A.hbits
/-- All Boolean wires of a node as one word. -/
@[expose] def cd (o i : Nat) : Nat := o + i * A.nodeW + A.bitW + 1 + 3 * A.hbits + 1
/-- Inverse witness for the pair `i < j`. -/
@[expose] def inv (o i j : Nat) : Nat := o + A.nodes * A.nodeW + i * A.nodes + j

/-- One when child slot `j` is used by the selected shape. -/
abbrev presentA (o i j : Nat) : Aff :=
  .block numShapes (fun t => (A.sel o i t, bit (decide (j < (shAt t).valence.length))))
/-- One when the selected shape has no payload. -/
abbrev unusedA (o i : Nat) : Aff :=
  .block numShapes (fun t => (A.sel o i t, bit (!(shAt t).uses)))
abbrev selA (o i : Nat) : Aff := .block numShapes (fun t => (A.sel o i t, basis (0 + t)))
abbrev payA (o i off : Nat) : Aff := .block A.pbits (fun k => (A.pay o i k, basis (off + k)))
abbrev hndA (o i j off : Nat) : Aff := .block A.hbits (fun k => (A.hnd o i j k, basis (off + k)))

abbrev headA (o i : Nat) : Aff := .add (A.selA o i) (A.payA o i numShapes)
abbrev codeA (o i : Nat) : Aff :=
  .add (.wire (A.hd o i))
    (.add (.add (A.hndA o i 0 (numShapes + A.pbits))
      (A.hndA o i 1 (numShapes + A.pbits + A.hbits)))
      (A.hndA o i 2 (numShapes + A.pbits + 2 * A.hbits)))

@[expose] def kidRows (o i j : Nat) : List (GateRow W) :=
  [mk3 (.add (.const F.one) (A.presentA o i j)) (A.hndA o i j 0) (.const F.zero)] ++
  ltRows (fun k => .wire (A.hnd o i j k)) (fun k => .const (bit (i.testBit k)))
    (A.lt o i j) A.hbits ++
  [mk3 (A.presentA o i j) (.add (.wire (A.lt o i j (A.hbits - 1))) (.const F.one))
    (.const F.zero)]

@[expose] def nodeRows (o i : Nat) : List (GateRow W) :=
  onehotRows (A.sel o i) numShapes (A.shp o i) ++
  (List.range A.pbits).map (fun k => boolRow (A.pay o i k)) ++
  (List.range 3).flatMap (fun j => (List.range A.hbits).map (fun k => boolRow (A.hnd o i j k))) ++
  [mk3 (A.unusedA o i) (A.payA o i 0) (.const F.zero)] ++
  (List.range 3).flatMap (A.kidRows o i) ++
  [zeroRow (.add (.wire (A.hd o i)) (A.headA o i)),
   zeroRow (.add (.wire (A.cd o i)) (A.codeA o i))]

@[expose] def rows (o : Nat) : List (GateRow W) :=
  (List.range A.nodes).flatMap (A.nodeRows o) ++
  (List.range A.nodes).flatMap (fun j =>
    (List.range j).map (fun i => nzRow (.add (.wire (A.cd o i)) (.wire (A.cd o j))) (A.inv o i j)))

end ArenaBounds

/-! ## Decoding -/

section Decode

variable (A : ArenaBounds) (o : Nat) (w : Array W)

@[expose] def arenaShape (i : Nat) : Sh := shAt (idxOf (wv w (A.shp o i)))
@[expose] def arenaPay (i : Nat) : Nat := natOf (fun k => rd (wv w (A.pay o i k))) A.pbits
@[expose] def arenaHnd (i j : Nat) : Nat := natOf (fun k => rd (wv w (A.hnd o i j k))) A.hbits

@[expose] def arenaNode (i : Nat) : ArenaNode24 :=
  (arenaShape A o w i).node (arenaPay A o w i)
    [arenaHnd A o w i 0, arenaHnd A o w i 1, arenaHnd A o w i 2]

/-- The nodes the private wires encode. -/
@[expose] def arenaNodes : List ArenaNode24 := (List.range A.nodes).map (arenaNode A o w)

end Decode

/-- The word of a selector and a payload. -/
@[expose] def headOf (A : ArenaBounds) (s q : Nat → Bool) : W :=
  F.add (pack s 0 numShapes) (pack q numShapes A.pbits)

/-- The word a node's Boolean wires pack into. -/
@[expose] def codeOf (A : ArenaBounds) (s q h0 h1 h2 : Nat → Bool) : W :=
  F.add (headOf A s q)
    (F.add (F.add (pack h0 (numShapes + A.pbits) A.hbits)
      (pack h1 (numShapes + A.pbits + A.hbits) A.hbits))
      (pack h2 (numShapes + A.pbits + 2 * A.hbits) A.hbits))

/-- What the rows of node `i` force, with `t` the selected table position. -/
structure NodeFacts (A : ArenaBounds) (o : Nat) (w : Array W) (i t : Nat) : Prop where
  hot : OneHot w (A.sel o i) numShapes (A.shp o i) t
  payBits : ∀ k < A.pbits, wv w (A.pay o i k) = bit (rd (wv w (A.pay o i k)))
  payZero : (shAt t).uses = false → ∀ k < A.pbits, rd (wv w (A.pay o i k)) = false
  hndBits : ∀ j < 3, ∀ k < A.hbits, wv w (A.hnd o i j k) = bit (rd (wv w (A.hnd o i j k)))
  hndZero : ∀ j < 3, ¬ j < (shAt t).valence.length →
    ∀ k < A.hbits, rd (wv w (A.hnd o i j k)) = false
  hndLt : ∀ j < 3, j < (shAt t).valence.length → arenaHnd A o w i j < i
  headW : wv w (A.hd o i) = headOf A (fun k => rd (wv w (A.sel o i k)))
    (fun k => rd (wv w (A.pay o i k)))
  codeW : wv w (A.cd o i) = codeOf A (fun k => rd (wv w (A.sel o i k)))
    (fun k => rd (wv w (A.pay o i k))) (fun k => rd (wv w (A.hnd o i 0 k)))
    (fun k => rd (wv w (A.hnd o i 1 k))) (fun k => rd (wv w (A.hnd o i 2 k)))

/-! ## Soundness -/

section Sound

variable {A : ArenaBounds} {o : Nat} {p w : Array W}

theorem kid_sound (ok : A.Ok) {i t j : Nat} (hi : i < A.nodes)
    (hot : OneHot w (A.sel o i) numShapes (A.shp o i) t)
    (bits : ∀ k < A.hbits, wv w (A.hnd o i j k) = bit (rd (wv w (A.hnd o i j k))))
    (h : ∀ g ∈ A.kidRows o i j, Holds p w g) :
    (¬ j < (shAt t).valence.length → ∀ k < A.hbits, rd (wv w (A.hnd o i j k)) = false) ∧
    (j < (shAt t).valence.length → arenaHnd A o w i j < i) := by
  obtain ⟨fit, _, hpos, _, ncap⟩ := ok
  have fit' : numShapes + A.pbits + 3 * A.hbits ≤ 192 := fit
  rw [ArenaBounds.kidRows, List.forall_mem_append, List.forall_mem_append] at h
  obtain ⟨⟨absent, ltr⟩, gate⟩ := h
  have P : (A.presentA o i j).val w = bit (decide (j < (shAt t).valence.length)) :=
    onehot_lookup hot (fun t => bit (decide (j < (shAt t).valence.length)))
  constructor
  · intro nlt
    have r := (holds_mk3 _ _ _ p w).mp (absent _ (List.mem_singleton.mpr rfl))
    simp only [Aff.val_add, Aff.val_const] at r
    rw [P, decide_eq_false nlt, bit_not, val_bits w (A.hnd o i j) 0 A.hbits bits] at r
    exact pack_eq_zero (by omega) ((F.one_mul _).symm.trans r)
  · intro lt
    have lv := (ltRows_iff (a := fun k => .wire (A.hnd o i j k))
      (b := fun k => .const (bit (i.testBit k))) (lx := A.lt o i j) (n := A.hbits) (p := p)
      (w := w) (fun k => rd (wv w (A.hnd o i j k))) (fun k => i.testBit k)
      (fun k hk => (Aff.val_wire _ w).trans (bits k hk)) (fun k _ => Aff.val_const _ w)).mp ltr
    have r := (holds_mk3 _ _ _ p w).mp (gate _ (List.mem_singleton.mpr rfl))
    simp only [Aff.val_add, Aff.val_const, Aff.val_wire] at r
    have e : A.hbits - 1 + 1 = A.hbits := by omega
    rw [P, decide_eq_true lt, lv (A.hbits - 1) (by omega), e] at r
    have b := bit_inj (b := true) (add_eq_zero ((F.one_mul _).symm.trans r))
    have cmp := (ltB_iff _ _ A.hbits).mp b
    rw [natOf_testBit_of_lt (Nat.lt_of_lt_of_le hi ncap)] at cmp
    exact cmp

theorem node_sound (ok : A.Ok) {i : Nat} (hi : i < A.nodes)
    (h : ∀ g ∈ A.nodeRows o i, Holds p w g) : ∃ t, NodeFacts A o w i t := by
  have fit : numShapes + A.pbits + 3 * A.hbits ≤ 192 := ok.1
  rw [ArenaBounds.nodeRows, List.forall_mem_append, List.forall_mem_append,
    List.forall_mem_append, List.forall_mem_append, List.forall_mem_append, forall_fam,
    forall_famL, forall_famL] at h
  obtain ⟨⟨⟨⟨⟨hot, payB⟩, hndB⟩, unused⟩, kids⟩, words⟩ := h
  obtain ⟨t, oh⟩ := onehot_sound (by decide) hot
  have payBits : ∀ k < A.pbits, wv w (A.pay o i k) = bit (rd (wv w (A.pay o i k))) :=
    fun k hk => (holds_boolRow _ p w).mp (payB k hk)
  have hndBits : ∀ j < 3, ∀ k < A.hbits,
      wv w (A.hnd o i j k) = bit (rd (wv w (A.hnd o i j k))) :=
    fun j hj k hk => (holds_boolRow _ p w).mp ((forall_fam _ _ _ _).mp (hndB j hj) k hk)
  have selBits : ∀ k < numShapes, wv w (A.sel o i k) = bit (rd (wv w (A.sel o i k))) := by
    intro k hk
    rw [oh.2.2 k hk, rd_bit]
  have hv : wv w (A.hd o i) = headOf A (fun k => rd (wv w (A.sel o i k)))
      (fun k => rd (wv w (A.pay o i k))) := by
    have r := (holds_zeroRow _ p w).mp (words _ List.mem_cons_self)
    simp only [Aff.val_add, Aff.val_wire] at r
    rw [val_bits w (A.sel o i) 0 numShapes selBits,
      val_bits w (A.pay o i) numShapes A.pbits payBits] at r
    exact add_eq_zero r
  refine ⟨t, oh, payBits, ?_, hndBits, ?_, ?_, hv, ?_⟩
  · intro nu
    have r := (holds_mk3 _ _ _ p w).mp (unused _ (List.mem_singleton.mpr rfl))
    rw [onehot_lookup oh (fun t => bit (!(shAt t).uses)), nu, Aff.val_const,
      val_bits w (A.pay o i) 0 A.pbits payBits] at r
    exact pack_eq_zero (by omega) ((F.one_mul _).symm.trans r)
  · intro j hj
    exact (kid_sound ok hi oh (hndBits j hj) (kids j hj)).1
  · intro j hj
    exact (kid_sound ok hi oh (hndBits j hj) (kids j hj)).2
  · have r := (holds_zeroRow _ p w).mp (words _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [Aff.val_add, Aff.val_wire] at r
    rw [hv, val_bits w (A.hnd o i 0) _ A.hbits (hndBits 0 (by decide)),
      val_bits w (A.hnd o i 1) _ A.hbits (hndBits 1 (by decide)),
      val_bits w (A.hnd o i 2) _ A.hbits (hndBits 2 (by decide))] at r
    exact add_eq_zero r

theorem arenaShape_eq {i t : Nat} (f : NodeFacts A o w i t) : arenaShape A o w i = shAt t := by
  show shAt (idxOf (wv w (A.shp o i))) = shAt t
  rw [f.hot.2.1, idxOf_embNat (Nat.lt_of_lt_of_le f.hot.1 (by decide))]

theorem arenaPay_lt (ok : A.Ok) (i : Nat) : arenaPay A o w i < UInt64.size :=
  Nat.lt_of_lt_of_le (natOf_lt _ _) (Nat.pow_le_pow_right (by decide) ok.2.1)

/-- Equal decoded nodes have equal encodings. -/
theorem node_code_eq (ok : A.Ok) {i j ti tj : Nat} (fi : NodeFacts A o w i ti)
    (fj : NodeFacts A o w j tj) (e : arenaNode A o w i = arenaNode A o w j) :
    wv w (A.cd o i) = wv w (A.cd o j) := by
  unfold arenaNode at e
  rw [arenaShape_eq fi, arenaShape_eq fj] at e
  have se := congrArg shapeOf e
  rw [shapeOf_node _ _ _ (arenaPay_lt ok i), shapeOf_node _ _ _ (arenaPay_lt ok j)] at se
  obtain ⟨shEq, payEq⟩ := Prod.mk.inj (Option.some.inj se)
  have tt : ti = tj := shAt_inj fi.hot.1 fj.hot.1 shEq
  subst tt
  have kids := Sh.node_inj (shAt ti) _ _ _ _ _ _ _ _ e
  have selEq : ∀ k < numShapes, rd (wv w (A.sel o i k)) = rd (wv w (A.sel o j k)) := by
    intro k hk
    rw [fi.hot.2.2 k hk, fj.hot.2.2 k hk]
  have payEq' : ∀ k < A.pbits, rd (wv w (A.pay o i k)) = rd (wv w (A.pay o j k)) := by
    intro k hk
    cases hu : (shAt ti).uses with
    | false => rw [fi.payZero hu k hk, fj.payZero hu k hk]
    | true =>
      rw [hu] at payEq
      exact natOf_inj (f := fun k => rd (wv w (A.pay o i k)))
        (g := fun k => rd (wv w (A.pay o j k))) payEq k hk
  have hEq (s : Nat) (hs : s < 3)
      (same : s < (shAt ti).valence.length → arenaHnd A o w i s = arenaHnd A o w j s) :
      ∀ k < A.hbits, rd (wv w (A.hnd o i s k)) = rd (wv w (A.hnd o j s k)) := by
    intro k hk
    by_cases l : s < (shAt ti).valence.length
    · exact natOf_inj (f := fun k => rd (wv w (A.hnd o i s k)))
        (g := fun k => rd (wv w (A.hnd o j s k))) (same l) k hk
    · rw [fi.hndZero s hs l k hk, fj.hndZero s hs l k hk]
  rw [fi.codeW, fj.codeW]
  simp only [codeOf, headOf]
  rw [pack_congr selEq, pack_congr payEq', pack_congr (hEq 0 (by decide) kids.1),
    pack_congr (hEq 1 (by decide) kids.2.1), pack_congr (hEq 2 (by decide) kids.2.2)]

theorem node_scoped {i t : Nat} (f : NodeFacts A o w i t) :
    HomoiconicArena.ScopedBelow i (arenaNode A o w i) := by
  unfold arenaNode
  rw [arenaShape_eq f]
  refine Sh.node_scoped _ _ _ _ (Sh.valence_len _) ?_
  intro j hj x hx
  have three := Sh.valence_len (shAt t)
  match j, hj, hx with
  | 0, l, hx => exact (Option.some.inj hx) ▸ f.hndLt 0 (by decide) l
  | 1, l, hx => exact (Option.some.inj hx) ▸ f.hndLt 1 (by decide) l
  | 2, l, hx => exact (Option.some.inj hx) ▸ f.hndLt 2 (by decide) l
  | j+3, l, _ => exact absurd l (by omega)

/-- What the arena rows force, node by node and pairwise. -/
theorem arena_facts (ok : A.Ok) (h : ∀ g ∈ A.rows o, Holds p w g) :
    (∀ i, i < A.nodes → ∃ t, NodeFacts A o w i t) ∧
    (∀ i j, i < j → j < A.nodes → arenaNode A o w i ≠ arenaNode A o w j) := by
  rw [ArenaBounds.rows, List.forall_mem_append, forall_famL, forall_famL] at h
  obtain ⟨nodes, pairs⟩ := h
  have facts : ∀ i, i < A.nodes → ∃ t, NodeFacts A o w i t :=
    fun i hi => node_sound ok hi (nodes i hi)
  refine ⟨facts, ?_⟩
  intro i j ij hj e
  obtain ⟨ti, fi⟩ := facts i (Nat.lt_trans ij hj)
  obtain ⟨tj, fj⟩ := facts j hj
  have nz := nzRow_sound ((forall_fam _ _ _ _).mp (pairs j hj) i ij)
  apply nz
  rw [Aff.val_add, Aff.val_wire, Aff.val_wire, node_code_eq ok fi fj e, add_self]

/-- Satisfying the rows forces the decoded nodes to be a valid arena: every
node is scoped below its own index and no two nodes are equal, so the arena
interned from them has exactly these nodes and passes the host validator. -/
theorem arena_sound (A : ArenaBounds) (o : Nat) (p w : Array W) (ok : A.Ok)
    (h : ∀ g ∈ A.rows o, Holds p w g) :
    (internAll (arenaNodes A o w)).nodes.toList = arenaNodes A o w ∧
    (internAll (arenaNodes A o w)).checkHomoiconicArenaValid = true := by
  obtain ⟨facts, distinct⟩ := arena_facts ok h
  have cap : (arenaNodes A o w).length < 2147483648 := by
    have a := ok.2.2.2.2
    have b : 2 ^ A.hbits ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) ok.2.2.2.1
    have c : (2:Nat) ^ 30 < 2147483648 := by decide
    rw [arenaNodes, List.length_map, List.length_range]
    omega
  have v := internAll_valid (arenaNodes A o w) cap
    (fun k nd hk => by
      obtain ⟨lt, rfl⟩ := getElem?_map_range _ _ _ _ hk
      obtain ⟨t, f⟩ := facts k lt
      exact node_scoped f)
    (nodup_map_range _ _ distinct)
  exact ⟨v.1, (HomoiconicArena.checkHomoiconicArenaValid_iff _).mpr v.2⟩

end Sound

end Aurora.Lithium.ZkCircuit
end
