module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.Custody.JortsAndPir

/-!
# Authmesh invocation under a narrowed grant

The three scalar scope forms and the 64-bit operation mask follow PanZk.Authmesh.Decision.
A name occupies exactly 50 bytes. The caller can attenuate its own registered grant.
The verifier fixes the principal, operation, object and challenge before accepting evidence.
-/

set_option autoImplicit false

@[expose] public section
namespace Aurora.Protocol.CustodyAndSettlement

open Aurora.Prelude (Hash256 defaultCompress256)
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes hash256ToBytes)

structure AuthmeshObject where
  bushel : UInt64
  name : BitVec 400
  deriving DecidableEq

inductive AuthmeshScope where
  | any
  | bushel (id : UInt64)
  | named (obj : AuthmeshObject)
  deriving DecidableEq

namespace AuthmeshScope

def covers : AuthmeshScope → AuthmeshObject → Bool
  | .any, _ => true
  | .bushel b, t => decide (t.bushel = b)
  | .named o, t => decide (t = o)

def narrows : AuthmeshScope → AuthmeshScope → Bool
  | _, .any => true
  | .bushel b, .bushel p => decide (b = p)
  | .named o, p => p.covers o
  | _, _ => false

theorem narrows_sound (c p : AuthmeshScope) (h : c.narrows p = true) :
    ∀ t, c.covers t = true → p.covers t = true := by
  intro t ht
  cases c with
  | any => cases p <;> first | rfl | cases h
  | bushel b =>
    cases p with
    | any => rfl
    | named => cases h
    | bushel b' =>
      obtain rfl : b = b' := of_decide_eq_true h
      exact ht
  | named obj =>
    obtain rfl : t = obj := of_decide_eq_true ht
    cases p <;> exact h

set_option exponentiation.threshold 400 in
theorem narrows_iff (c p : AuthmeshScope) :
    c.narrows p = true ↔ ∀ t, c.covers t = true → p.covers t = true := by
  refine ⟨narrows_sound _ _, fun h => ?_⟩
  have distinct (b : UInt64) (t : AuthmeshObject)
      (x : (AuthmeshObject.mk b 0) = t) (y : (AuthmeshObject.mk b 1) = t) : False :=
    (by decide : (0 : BitVec 400) ≠ 1) (congrArg AuthmeshObject.name (x.trans y.symm))
  cases c with
  | named t =>
    have ht := h t (decide_eq_true rfl)
    cases p <;> exact ht
  | any =>
    cases p with
    | any => rfl
    | bushel b =>
      have x : (0 : UInt64) = b := of_decide_eq_true (h ⟨0,0⟩ rfl)
      have y : (1 : UInt64) = b := of_decide_eq_true (h ⟨1,0⟩ rfl)
      exact False.elim ((by decide : (0 : UInt64) ≠ 1) (x.trans y.symm))
    | named t => exact False.elim (distinct 0 t (of_decide_eq_true (h ⟨0,0⟩ rfl))
        (of_decide_eq_true (h ⟨0,1⟩ rfl)))
  | bushel b =>
    cases p with
    | any => rfl
    | bushel q => exact h ⟨b,0⟩ (decide_eq_true rfl)
    | named t => exact False.elim (distinct b t
        (of_decide_eq_true (h ⟨b,0⟩ (decide_eq_true rfl)))
        (of_decide_eq_true (h ⟨b,1⟩ (decide_eq_true rfl))))

def encode : AuthmeshScope → List UInt8
  | .any => [0]
  | .bushel b => 1 :: leBytes 8 b.toNat
  | .named t => 2 :: (leBytes 8 t.bushel.toNat ++ leBytes 50 t.name.toNat)

end AuthmeshScope

structure AuthmeshGrant where
  root : UInt64
  holder : UInt64
  scope : AuthmeshScope
  mask : BitVec 64
  offset : UInt64
  capacity : UInt64
  expiry : UInt64

def AuthmeshGrant.endOffset (g : AuthmeshGrant) : Nat := g.offset.toNat + g.capacity.toNat

def AuthmeshGrant.encode (g : AuthmeshGrant) : List UInt8 :=
  [g.root.toNat, g.holder.toNat, g.mask.toNat, g.offset.toNat, g.capacity.toNat,
    g.expiry.toNat].flatMap (leBytes 8) ++ g.scope.encode

/-- Trusted invocation parameters. The application stores the counter per credential. -/
structure AuthmeshFrame where
  parent : AuthmeshGrant
  actor : UInt64
  target : AuthmeshObject
  op : UInt64
  era : UInt64
  challenge : Hash256
  last : UInt64

structure AuthmeshCall where
  child : AuthmeshGrant
  nonce : UInt64

/-- The authentication method gets a separate domain byte. Each variable-length
scope carries a constructor byte determining its exact size. -/
def authmeshMessage (f : AuthmeshFrame) (c : AuthmeshCall) (domain : UInt8) : Hash256 :=
  keccak256Bytes (([0x41, 0x4d, 1, domain] ++ (hash256ToBytes f.challenge).toList ++
    f.parent.encode ++ c.child.encode ++ (AuthmeshScope.named f.target).encode ++
    [f.actor, f.op, f.era, c.nonce].flatMap (fun x => leBytes 8 x.toNat)).toByteArray)

/-- Addition in Nat prevents a wrapped slice end from passing containment.
The inclusive expiry check follows live64. -/
def authmeshAllows (f : AuthmeshFrame) (c : AuthmeshCall) : Bool :=
  let p := f.parent
  let g := c.child
  decide (p.holder = f.actor) && decide (g.holder = f.actor) && decide (g.root = p.root) &&
  g.scope.narrows p.scope && g.scope.covers f.target &&
  decide (g.mask &&& p.mask = g.mask) && decide (f.op < 64) && g.mask.getLsbD f.op.toNat &&
  decide (p.endOffset < 2^64) && decide (p.offset ≤ g.offset) &&
  decide (g.endOffset ≤ p.endOffset) && decide (f.era ≤ g.expiry) &&
  decide (g.expiry ≤ p.expiry) && decide (f.last < c.nonce)

structure AuthmeshAuthorized (f : AuthmeshFrame) (c : AuthmeshCall) : Prop where
  principal : f.parent.holder = f.actor
  holder : c.child.holder = f.actor
  sameRoot : c.child.root = f.parent.root
  scope : ∀ t, c.child.scope.covers t = true → f.parent.scope.covers t = true
  target : c.child.scope.covers f.target = true
  parentTarget : f.parent.scope.covers f.target = true
  ops : ∀ i, c.child.mask.getLsbD i = true → f.parent.mask.getLsbD i = true
  inRange : f.op < 64
  permitted : c.child.mask.getLsbD f.op.toNat = true
  parentPermits : f.parent.mask.getLsbD f.op.toNat = true
  bounded : f.parent.endOffset < 2^64
  sliceStart : f.parent.offset ≤ c.child.offset
  sliceEnd : c.child.endOffset ≤ f.parent.endOffset
  live : f.era ≤ c.child.expiry
  expiry : c.child.expiry ≤ f.parent.expiry
  advance : f.last < c.nonce

theorem authmeshAllows_sound (f : AuthmeshFrame) (c : AuthmeshCall)
    (h : authmeshAllows f c = true) : AuthmeshAuthorized f c := by
  simp only [authmeshAllows, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨p,a,r,s,t,m,b,o,e,l,u,x,y,z⟩ := h
  have sub := AuthmeshScope.narrows_sound _ _ s
  have ops : ∀ i, c.child.mask.getLsbD i = true → f.parent.mask.getLsbD i = true := by
    intro i hi
    have eq := congrArg (fun w : BitVec 64 => w.getLsbD i) m
    simpa only [BitVec.getLsbD_and, hi, Bool.true_and] using eq
  exact ⟨p,a,r,sub,t,sub _ t,ops,b,o,ops _ o,e,l,u,x,y,z⟩

theorem authmeshAllows_iff (f : AuthmeshFrame) (c : AuthmeshCall) :
    authmeshAllows f c = true ↔ AuthmeshAuthorized f c := by
  refine ⟨authmeshAllows_sound _ _, fun h => ?_⟩
  have masks : c.child.mask &&& f.parent.mask = c.child.mask := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and]
    cases hi : c.child.mask.getLsbD i with
    | false => rfl
    | true => rw [h.ops i hi]; rfl
  simp only [authmeshAllows, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact ⟨h.principal,h.holder,h.sameRoot,(AuthmeshScope.narrows_iff _ _).mpr h.scope,
    h.target,masks,h.inRange,h.permitted,h.bounded,h.sliceStart,h.sliceEnd,h.live,h.expiry,h.advance⟩

set_option exponentiation.threshold 400 in
theorem authmesh_narrow_invocation :
    let obj : AuthmeshObject := ⟨71,42⟩
    let g : AuthmeshGrant := ⟨2,7,.bushel 71,15,0,100,10⟩
    let f : AuthmeshFrame := ⟨g,7,obj,1,9,⟨1,2,3,4⟩,5⟩
    let c : AuthmeshCall := ⟨{g with scope := .named obj, mask := 2, offset := 4, capacity := 96, expiry := 9},6⟩
    authmeshAllows f c = true ∧
    authmeshAllows f {c with child := {c.child with scope := .any}} = false ∧
    authmeshAllows f {c with child := {c.child with mask := 18}} = false ∧
    authmeshAllows f {c with nonce := 5} = false := by decide

end Aurora.Protocol.CustodyAndSettlement
end
