module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
public import Aurora.Protocol.Custody.VaultSharesAndSurb
public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Exec.KeccakBytes
public import Aurora.Protocol.Transport.Streaming

public section

namespace Aurora.Protocol.Transport
open Aurora.Protocol.CustodyAndSettlement
open Aurora.Exec.KeccakDuplexMerkle (keccak256Bytes)
open Aurora.Prelude (Hash256)

/-! ## Cauchy Reed–Solomon over an arbitrary field

A column is a list of (pole, payload symbol) pairs. Each survivor has a distinct
abscissa outside the poles. Authenticate each stripe first. The decoder below
eliminates one pole per round without requesting a matrix inverse as evidence.
Apply columnwise for multi-symbol packets. -/
namespace Cauchy
open Lean.Grind
variable {F : Type} [Field F]

@[expose] def eval (x : F) : List (F × F) → F
  | [] => 0
  | (y, m) :: rest => m / (x - y) + eval x rest

@[expose] def stripe (data : List (F × F)) (xs : List F) : List (F × F) :=
  xs.map fun x => (x, eval x data)

@[expose] def reduceRow (a x u : F) (p : F × F) : F × F :=
  (p.1, ((p.1 - a) * p.2 - (x - a) * u) / (x - p.1))

@[expose] def scale (a x : F) (p : F × F) : F × F :=
  (p.1, p.2 * (p.1 - a) / (x - p.1))

@[expose] def unscale (a x : F) (p : F × F) : F × F :=
  (p.1, p.2 * (x - p.1) / (p.1 - a))

@[expose] def recover : List F → List (F × F) → List (F × F)
  | a :: poles, (x, u) :: ys =>
    let tail := (recover poles (ys.map (reduceRow a x u))).map (unscale a x)
    (a, (x - a) * (u - eval x tail)) :: tail
  | _, _ => []

private theorem cancel {x y : F} (h : x ≠ y) (m : F) :
    m / (x - y) * (x - y) = m := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.inv_mul_cancel (fun e => h (AddCommGroup.sub_eq_zero_iff.mp e)), Semiring.mul_one]

private theorem divEq {x y u v : F} (h : x ≠ y) (he : u = v * (x - y)) :
    u / (x - y) = v := by
  rw [he, Field.div_eq_mul_inv, Semiring.mul_assoc,
    Field.mul_inv_cancel (fun e => h (AddCommGroup.sub_eq_zero_iff.mp e)), Semiring.mul_one]

private theorem step (a x z : F) (ds : List (F × F))
    (hx : x ∉ ds.map Prod.fst) (hz : z ∉ ds.map Prod.fst) :
    (z - a) * eval z ds - (x - a) * eval x ds =
      eval z (ds.map (scale a x)) * (x - z) := by
  induction ds with
  | nil => simp only [eval, List.map_nil, Semiring.mul_zero, Semiring.zero_mul,
      AddCommGroup.sub_self]
  | cons p ps ih =>
    obtain ⟨y, m⟩ := p
    simp only [List.map_cons, List.mem_cons, _root_.not_or] at hx hz
    specialize ih hx.2 hz.2
    simp only [List.map_cons, scale, eval]
    have hterm : (z - a) * (m / (z - y)) - (x - a) * (m / (x - y)) =
        m * (y - a) / (x - y) / (z - y) * (x - z) := by
      have e : ∀ u v : F, u * (z - y) * (x - y) = v * (z - y) * (x - y) → u = v := by
        intro u v he
        have eq := divEq hx.1 he
        rw [divEq hx.1 rfl] at eq
        have ee := divEq hz.1 eq
        rwa [divEq hz.1 rfl] at ee
      apply e
      calc
        _ = (z - a) * (m / (z - y) * (z - y)) * (x - y) -
              (x - a) * (m / (x - y) * (x - y)) * (z - y) := by grind
        _ = (m * (y - a) / (x - y) / (z - y) * (z - y) * (x - y)) * (x - z) := by
              rw [cancel hz.1, cancel hx.1, cancel hz.1, cancel hx.1]
              grind
        _ = _ := by grind
    rw [Semiring.left_distrib, Semiring.left_distrib (x - a), Semiring.right_distrib,
        ← ih, ← hterm]
    grind

private theorem reduce_stripe (a m x : F) (ds : List (F × F)) (xs : List F)
    (hx : x ∉ a :: ds.map Prod.fst) (hn : x ∉ xs)
    (hd : ∀ z ∈ xs, z ∉ a :: ds.map Prod.fst) :
    (stripe ((a,m) :: ds) xs).map (reduceRow a x (eval x ((a,m) :: ds))) =
      stripe (ds.map (scale a x)) xs := by
  simp only [stripe, List.map_map]
  apply List.map_congr_left
  intro z hz
  have h := hd z hz
  simp only [List.mem_cons, _root_.not_or] at hx h
  simp only [Function.comp_apply, reduceRow, eval, Prod.mk.injEq, true_and]
  apply divEq (show x ≠ z from fun e => hn (e.symm ▸ hz))
  rw [Semiring.left_distrib, Semiring.left_distrib (x - a),
      CommSemiring.mul_comm (z - a) (m / _), CommSemiring.mul_comm (x - a) (m / _),
      cancel h.1, cancel hx.1, ← step a x z ds hx.2 h.2]
  grind

/-- Any k authentic surviving stripes, in any order. No polynomial root
or nonsingularity oracle, and no fixed k, n or characteristic. -/
theorem any_k (data : List (F × F)) (xs : List F)
    (hp : (data.map Prod.fst).Nodup) (hn : xs.Nodup)
    (hd : ∀ z ∈ xs, z ∉ data.map Prod.fst) (hk : data.length ≤ xs.length) :
    recover (data.map Prod.fst) (stripe data xs) = data := by
  generalize he : data.length = n at hk
  induction n generalizing data xs with
  | zero =>
    cases data with
    | nil => cases xs <;> rfl
    | cons => simp at he
  | succ n ih =>
    obtain _ | ⟨⟨a,m⟩,ds⟩ := data
    · simp at he
    simp only [List.length_cons, Nat.succ.injEq] at he
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.map_cons, List.nodup_cons] at hp hn hd
      have hx := hd x List.mem_cons_self
      have hu : (ds.map (scale a x)).map (unscale a x) = ds := by
        rw [List.map_map]
        conv => rhs; rw [← List.map_id (l := ds)]
        apply List.map_congr_left
        intro p he
        have hy : p.1 ∈ ds.map Prod.fst := List.mem_map_of_mem he
        have h1 : x ≠ p.1 := fun e => hx (List.mem_cons_of_mem _ (e.symm ▸ hy))
        have h2 : p.1 ≠ a := fun e => hp.1 (e ▸ hy)
        simp only [Function.comp_apply, scale, unscale, cancel h1, divEq h2 rfl, id]
      have hh : (ds.map (scale a x)).map Prod.fst = ds.map Prod.fst := by
        rw [List.map_map]; rfl
      have aux : ∀ z ∈ xs, z ∉ ds.map Prod.fst :=
        fun z hz h => hd z (List.mem_cons_of_mem _ hz) (List.mem_cons_of_mem _ h)
      have hr := ih (ds.map (scale a x)) xs (by rw [hh]; exact hp.2) hn.2
        (by rw [hh]; exact aux) (by simpa using he) (by simpa using hk)
      rw [hh] at hr
      change recover (a :: ds.map Prod.fst)
        ((x, eval x ((a,m) :: ds)) :: stripe ((a,m) :: ds) xs) = _
      rw [recover, reduce_stripe a m x ds xs hx hn.1 (fun z hz => hd z (List.mem_cons_of_mem _ hz)),
        hr, hu]
      have hxa : x ≠ a := fun e => hx (List.mem_cons.mpr (.inl e))
      simp only [eval, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      rw [CommSemiring.mul_comm, show m / (x - a) + eval x ds - eval x ds =
        m / (x - a) by grind, cancel hxa]

end Cauchy
/-! ## HORNET data plane

Chen et al., HORNET §4.3.2, algorithms 3–4. This compact symmetric
profile uses fresh per-packet setup tickets in place of the ancestor's
stateful 16-byte lookup labels. The relay seals a 20-byte segment (next
hop, exclusive expiry, IV contribution), then authenticates the *entire*
masked tail and payload. Setup must ensure fresh IVs per relay and protect
the exported session keys. We prove functional correctness, not anonymity,
PRF security or compatibility with the larger hybrid KEM wire format. -/
namespace Hornet

structure Context where
  tick : UInt64
  cohort : UInt32
  iv : BitVec 96

structure Segment where
  nextHop : BitVec 32
  expTick : BitVec 64
  iv : BitVec 64

structure Slot where
  fs : Segment
  mac : BitVec 128

structure Packet where
  ctx : Context
  head : Slot
  middle : Slot
  last : Slot
  body : List UInt8

@[expose] def Context.bytes (c : Context) :=
  leBytes 8 c.tick.toNat ++ leBytes 4 c.cohort.toNat ++ leBytes 12 c.iv.toNat

@[expose] def Segment.bytes (r : Segment) :=
  leBytes 4 r.nextHop.toNat ++ leBytes 8 r.expTick.toNat ++ leBytes 8 r.iv.toNat

@[expose] def Slot.bytes (s : Slot) := s.fs.bytes ++ leBytes 16 s.mac.toNat

@[expose] def Packet.header (p : Packet) :=
  p.ctx.bytes ++ p.head.bytes ++ p.middle.bytes ++ p.last.bytes

theorem header_length (p : Packet) : p.header.length = 132 := by
  simp only [Packet.header, Context.bytes, Slot.bytes, Segment.bytes,
    List.length_append, leBytes_length]

/-- Separate domains for FS sealing, session keys, padding, body and MAC. -/
@[expose] def derive (k : Hash256) (d : UInt8) (xs : List UInt8) : Hash256 :=
  keccak256Bytes ⟨(d :: (hashBytes k ++ xs)).toArray⟩

@[expose] def maskSeg (h : Hash256) (s : Segment) : Segment :=
  ⟨BitVec.ofNat 32 h.w0.toNat ^^^ s.nextHop, h.w1.toBitVec ^^^ s.expTick, h.w2.toBitVec ^^^ s.iv⟩

@[expose] def maskSlot (k : Hash256) (d : UInt8) (s : Slot) : Slot :=
  let h := derive k d [1]
  ⟨maskSeg (derive k d [0]) s.fs, wordPair128 h.w0 h.w1 ^^^ s.mac⟩

theorem seg_cancel (h : Hash256) (s : Segment) : maskSeg h (maskSeg h s) = s := by
  simp only [maskSeg, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem slot_cancel (k : Hash256) (d : UInt8) (s : Slot) :
    maskSlot k d (maskSlot k d s) = s := by
  simp only [maskSlot, seg_cancel, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[expose] def pad (k : Hash256) : Slot := maskSlot k 6 ⟨⟨0,0,0⟩,0⟩

@[expose] def crypt (k : Hash256) (xs : List UInt8) : List UInt8 :=
  xs.mapIdx fun i b => (derive k 7 (leBytes 8 i)).w0.toUInt8 ^^^ b

theorem crypt_cancel (k : Hash256) (xs : List UInt8) : crypt k (crypt k xs) = xs := by
  apply List.ext_getElem
  · simp only [crypt, List.length_mapIdx]
  · intro i h₁ h₂
    simp only [crypt, List.getElem_mapIdx, ← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor]

@[expose] def tag (k : Hash256) (c : Context) (fs : Segment) (b d : Slot) (ys : List UInt8) :=
  let h := derive k 8 (c.bytes ++ fs.bytes ++ b.bytes ++ d.bytes ++ ys)
  wordPair128 h.w0 h.w1

/-- Sent to the origin over the authenticated setup channel. Relay keeps only svKey. -/
structure Ticket where
  ctx : Context
  fs : Segment
  session : Hash256

@[expose] def issue (svKey : Hash256) (c : Context) (r : Segment) : Ticket :=
  let fs := maskSeg (derive svKey 1 c.bytes) r
  ⟨c, fs, derive svKey 2 (c.bytes ++ fs.bytes)⟩

@[expose] def nextCtx (k : Hash256) (c : Context) (r : Segment) : Context :=
  let h := derive k 3 (c.bytes ++ r.bytes)
  { c with iv := BitVec.ofNat 96 (wordPair128 h.w0 h.w1).toNat }

@[expose] def wrap (t : Ticket) (a b : Slot) (xs : List UInt8) : Packet :=
  let u := maskSlot t.session 4 a
  let v := maskSlot t.session 5 b
  let ys := crypt t.session xs
  ⟨t.ctx, ⟨t.fs, tag t.session t.ctx t.fs u v ys⟩, u, v, ys⟩

/-- No per-flow state argument, no updated table. Check expiry against local time. -/
@[expose] def forward (svKey : Hash256) (now : Nat) (p : Packet) :
    Option (BitVec 32 × Packet) :=
  let r := maskSeg (derive svKey 1 p.ctx.bytes) p.head.fs
  let k := derive svKey 2 (p.ctx.bytes ++ p.head.fs.bytes)
  if p.head.mac = tag k p.ctx p.head.fs p.middle p.last p.body ∧
      p.ctx.tick.toNat ≤ now ∧ now < r.expTick.toNat then
    some (r.nextHop, ⟨nextCtx k p.ctx r, maskSlot k 4 p.middle, maskSlot k 5 p.last,
      pad k, crypt k p.body⟩)
  else none

theorem forward_exact (sv : Hash256) (c : Context) (r : Segment) (now : Nat)
    (a b : Slot) (xs : List UInt8) :
    let t := issue sv c r
    forward sv now (wrap t a b xs) =
      if c.tick.toNat ≤ now ∧ now < r.expTick.toNat then
        some (r.nextHop, ⟨nextCtx t.session c r, a, b, pad t.session, xs⟩)
      else none := by
  simp only [forward, wrap, issue, seg_cancel, slot_cancel, crypt_cancel, true_and]

theorem expired_rejected (sv : Hash256) (c : Context) (r : Segment) (now : Nat)
    (a b : Slot) (xs : List UInt8) (expired : r.expTick.toNat ≤ now) :
    forward sv now (wrap (issue sv c r) a b xs) = none := by
  rw [forward_exact]
  simp only [Nat.not_lt.mpr expired, and_false, ↓reduceIte]

/-- Compute padding backwards. In the third hop's tail, the first filler
has already crossed hop two, and the second filler was just appended. -/
@[expose] def assemble (a b c : Ticket) (xs : List UInt8) : Packet :=
  let third := wrap c (maskSlot c.session 4 (maskSlot b.session 5 (pad a.session)))
    (maskSlot c.session 5 (pad b.session)) xs
  let second := wrap b third.head third.middle third.body
  wrap a second.head second.middle second.body

@[expose] def circuit (s t u : Hash256) (now : Nat) (p : Packet) :
    Option (BitVec 32 × BitVec 32 × BitVec 32 × List UInt8) := do
  let (i,q) ← forward s now p
  let (j,r) ← forward t now q
  let (k,d) ← forward u now r
  return (i,j,k,d.body)

theorem circuit_exact (s t u : Hash256) (c : Context) (r₁ r₂ r₃ : Segment)
    (now : Nat) (xs : List UInt8) (start : c.tick.toNat ≤ now)
    (e₁ : now < r₁.expTick.toNat) (e₂ : now < r₂.expTick.toNat) (e₃ : now < r₃.expTick.toNat) :
    let a := issue s c r₁
    let d := nextCtx a.session c r₁
    let b := issue t d r₂
    let e := nextCtx b.session d r₂
    circuit s t u now (assemble a b (issue u e r₃) xs) =
      some (r₁.nextHop, r₂.nextHop, r₃.nextHop, xs) := by
  let a := issue s c r₁
  let d := nextCtx a.session c r₁
  let b := issue t d r₂
  let e := nextCtx b.session d r₂
  let last := issue u e r₃
  let f := wrap last (maskSlot last.session 4 (maskSlot b.session 5 (pad a.session)))
    (maskSlot last.session 5 (pad b.session)) xs
  let g := wrap b f.head f.middle f.body
  have hf : f.last = pad b.session := slot_cancel last.session 5 (pad b.session)
  have hg : g.last = pad a.session := by simp only [g, f, wrap, slot_cancel]
  have layer (sv : Hash256) (ctx : Context) (r : Segment) (p : Packet)
      (hx : ctx.tick.toNat ≤ now) (hy : now < r.expTick.toNat)
      (hc : p.ctx = nextCtx (issue sv ctx r).session ctx r)
      (hp : p.last = pad (issue sv ctx r).session) :
      forward sv now (wrap (issue sv ctx r) p.head p.middle p.body) =
        some (r.nextHop,p) := by
    rw [forward_exact, ite_eq_left ⟨hx,hy⟩, ← hc, ← hp]
  have h1 := layer s c r₁ g start e₁ rfl hg
  have h2 := layer t d r₂ f start e₂ rfl hf
  have h3 : (forward u now f).map (fun z => (z.1,z.2.body)) = some (r₃.nextHop,xs) := by
    unfold f last
    rw [forward_exact, ite_eq_left ⟨show e.tick.toNat ≤ now from start,e₃⟩]
    rfl
  change circuit s t u now (wrap (issue s c r₁) g.head g.middle g.body) = _
  unfold circuit
  rw [h1]
  change (do
    let (j,r) ← forward t now g
    let (k,w) ← forward u now r
    return (r₁.nextHop,j,k,w.body)) = _
  rw [show forward t now g = some (r₂.nextHop,f) from h2]
  change (do
    let (k,w) ← forward u now f
    return (r₁.nextHop,r₂.nextHop,k,w.body)) = _
  cases h : forward u now f with
  | none => rw [h] at h3; cases h3
  | some z =>
    rw [h] at h3
    exact congrArg (fun v => some (r₁.nextHop,r₂.nextHop,v)) (Option.some.inj h3)

/-- First carry the reply packet inside the onion. At the receiving end
dispatch only if the delivered bytes agree, then consume the SURB once. -/
@[expose] def receiveReply (H : Hash256 → Hash256 → Hash256) (relay : RelayState)
    (h : SurbHopHeader) (wire : List UInt8) : Option (SurbPayload × RelayState) :=
  if wire = encodeSurbHop h then peelSurbHop H relay h else none

theorem circuit_reply (s t u : Hash256) (c : Context) (r₁ r₂ r₃ : Segment)
    (now : Nat) (start : c.tick.toNat ≤ now)
    (e₁ : now < r₁.expTick.toNat) (e₂ : now < r₂.expTick.toNat) (e₃ : now < r₃.expTick.toNat)
    (H : Hash256 → Hash256 → Hash256) (relay : RelayState) (i : UInt32)
    (route : Hash256) (nonce : UInt64) (p : SurbPayload) (h : SurbHopHeader)
    (fresh : relay.seen nonce = false)
    (ok : sealSurbHop H (deriveSurbHopKey H relay.epochSecret i relay.epoch)
      i relay.epoch route nonce p = some h) :
    let a := issue s c r₁
    let d := nextCtx a.session c r₁
    let b := issue t d r₂
    let e := nextCtx b.session d r₂
    let packet := assemble a b (issue u e r₃) (encodeSurbHop h)
    ((circuit s t u now packet).bind (fun v => receiveReply H relay h v.2.2.2)) =
      some (p,{relay with seen := fun n => n == nonce || relay.seen n}) := by
  dsimp only
  rw [circuit_exact s t u c r₁ r₂ r₃ now _ start e₁ e₂ e₃]
  simpa only [Option.bind_some, receiveReply, ↓reduceIte] using
    peelSurbHop_sealed H relay i route nonce p h fresh ok

end Hornet

/-! ## Cohort routing. The caller supplies a fresh unbiased bounded draw per slot. -/
@[expose] def swapAt {n : Nat} (i j p : Fin n) :=
  if p = i then j else if p = j then i else p

theorem swapAt_twice {n : Nat} (i j p : Fin n) : swapAt i j (swapAt i j p) = p := by
  unfold swapAt
  split <;> split <;> grind

@[expose] def fisherYates {n : Nat} (draw : (i : Fin n) → Fin (i.val + 1)) :
    SimpleEquiv (Fin n) (Fin n) :=
  (List.finRange n).reverse.foldl (fun acc i =>
    let j : Fin n := ⟨(draw i).val, Nat.lt_of_lt_of_le (draw i).isLt i.isLt⟩
    acc.trans ⟨swapAt i j, swapAt i j, swapAt_twice i j, swapAt_twice i j⟩)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩

theorem fisherYates_bijective {n : Nat} (draw : (i : Fin n) → Fin (i.val + 1)) :
    let p := fisherYates draw
    (∀ i j, p.toFun i = p.toFun j → i = j) ∧ (∀ j, ∃ i, p.toFun i = j) := by
  let p := fisherYates draw
  exact ⟨fun i j e => (p.left_inv i).symm.trans ((congrArg p.invFun e).trans (p.left_inv j)),
    fun j => ⟨p.invFun j,p.right_inv j⟩⟩

/-- After erasures, the original abscissa travels with the authenticated
shard. It is independent of the physical position in the shuffled cohort. -/
@[expose] def dispatchStripe {F : Type} [Lean.Grind.Field F] {n : Nat}
    (data : List (F × F)) (xs : Fin n → F) (draw : (i : Fin n) → Fin (i.val + 1))
    (j : Fin n) : F × F :=
  let x := xs ((fisherYates draw).invFun j)
  (x, Cauchy.eval x data)

theorem recover_cohort {F : Type} [Lean.Grind.Field F] {n : Nat}
    (data : List (F × F)) (xs : Fin n → F) (draw : (i : Fin n) → Fin (i.val + 1))
    (survivors : List (Fin n)) (hp : (data.map Prod.fst).Nodup)
    (hn : (survivors.map xs).Nodup) (hd : ∀ z ∈ survivors.map xs, z ∉ data.map Prod.fst)
    (hk : data.length ≤ survivors.length) :
    Cauchy.recover (data.map Prod.fst)
      ((survivors.map (fisherYates draw).toFun).map (dispatchStripe data xs draw)) = data := by
  have h := Cauchy.any_k data (survivors.map xs) hp hn hd (by simpa only [List.length_map])
  simp only [List.map_map, dispatchStripe, Function.comp_def, SimpleEquiv.left_inv]
  simpa only [Cauchy.stripe, List.map_map, Function.comp_def] using h

/-! A byte can be injected without loss into F₂₅₇. Parity symbols
must retain the ninth bit. Scope the instance to this adapter since
ordinary Fin division is integer division. -/
namespace Cauchy

@[expose] def inv257 (x : Fin 257) : Fin 257 :=
  ⟨(x.val ^ 255) % 257, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
theorem inv257_ok : ∀ x : Fin 257, (x ≠ 0 → x * inv257 x = 1) ∧ inv257 (inv257 x) = x := by
  decide

@[expose, instance_reducible] def symbolField : Lean.Grind.Field (Fin 257) where
  toCommRing := inferInstance
  toInv := ⟨inv257⟩
  toDiv := ⟨fun x y => x * inv257 y⟩
  zpow := ⟨fun x z => match z with
    | .ofNat n => x ^ n
    | .negSucc n => inv257 (x ^ (n+1))⟩
  div_eq_mul_inv _ _ := rfl
  inv_zero := rfl
  zero_ne_one := by decide
  mul_inv_cancel := fun {x} => (inv257_ok x).1
  zpow_zero := Fin.pow_zero
  zpow_succ := Fin.pow_succ
  zpow_neg a n := by
    cases n with
    | ofNat n =>
      cases n with
      | zero =>
        change a ^ (0 : Nat) = inv257 (a ^ (0 : Nat))
        rw [Fin.pow_zero]
        rfl
      | succ => rfl
    | negSucc n => exact (inv257_ok (a ^ (n+1))).2.symm

attribute [local instance] symbolField

/-- Reject repeated or out-of-domain labels instead of silently
returning a value computed using a zero denominator. -/
@[expose] def decode (poles : List (Fin 257)) (ys : List (Fin 257 × Fin 257)) :
    Option (List (Fin 257 × Fin 257)) :=
  if poles.length ≤ ys.length ∧ poles.Nodup ∧ (ys.map Prod.fst).Nodup ∧
      (ys.map Prod.fst).all (fun x => !(poles.contains x)) then
    some (recover poles ys)
  else none

theorem decode_stripe (ds : List (Fin 257 × Fin 257)) (xs : List (Fin 257))
    (hp : (ds.map Prod.fst).Nodup) (hn : xs.Nodup)
    (hd : ∀ z ∈ xs, z ∉ ds.map Prod.fst) (hk : ds.length ≤ xs.length) :
    decode (ds.map Prod.fst) (stripe ds xs) = some ds := by
  have e : (stripe ds xs).map Prod.fst = xs := by
    rw [stripe, List.map_map]
    exact List.map_id xs
  unfold decode
  rw [e, any_k ds xs hp hn hd hk]
  apply ite_eq_left
  refine ⟨by simpa only [stripe, List.length_map] using hk, hp, hn, List.all_eq_true.mpr ?_⟩
  intro x hx
  simpa using hd x hx

theorem duplicate_stripe_rejected (poles : List (Fin 257)) (x y z : Fin 257)
    (rest : List (Fin 257 × Fin 257)) :
    decode poles ((x,y) :: (x,z) :: rest) = none := by simp [decode]

end Cauchy

/-! ## Relay metering

DTIK0001 with the DTABPW01 domain and legacy Keccak-256. A payee account
is updated separately from the stateless forwarding plane. -/
namespace PayWord

structure Tick where
  tab : Hash256
  allowance : Hash256
  index : UInt32
  preimage : Hash256

@[expose] def Tick.bytes (t : Tick) : List UInt8 :=
  [68,84,73,75,48,48,48,49] ++ hashBytes t.tab ++ hashBytes t.allowance ++
    leBytes 4 t.index.toNat ++ hashBytes t.preimage

theorem tick_length (t : Tick) : t.bytes.length = 108 := by
  simp only [Tick.bytes, hashBytes, List.length_append, leBytes_length]
  rfl

@[expose] def step (tab chain x : Hash256) :=
  keccak256Bytes ⟨([68,84,65,66,80,87,48,49] ++ hashBytes tab ++ hashBytes chain ++
    hashBytes x).toArray⟩

@[expose] def walk (tab chain : Hash256) : Nat → Hash256 → Hash256
  | 0, x => x
  | n+1, x => walk tab chain n (step tab chain x)

theorem walk_add (tab chain : Hash256) (m n : Nat) (x : Hash256) :
    walk tab chain m (walk tab chain n x) = walk tab chain (m+n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (step tab chain x)

@[expose] def word (tab chain seed : Hash256) (n i : Nat) := walk tab chain (n-i) seed

theorem chain_exact (tab chain seed : Hash256) (n i j : Nat) (lo : i ≤ j) (hi : j ≤ n) :
    walk tab chain (j-i) (word tab chain seed n j) = word tab chain seed n i := by
  unfold word
  rw [walk_add, show j-i+(n-j) = n-i by omega]

structure Meter where
  tab : Hash256
  allowance : Hash256
  chain : Hash256
  limit : Nat
  paid : Nat
  checkpoint : Hash256
  worker : ProbationShadowSlot

@[expose] def redeem (m : Meter) (t : Tick) (cap : Nat) : Option Meter :=
  let d := t.index.toNat - m.paid
  if t.tab = m.tab ∧ t.allowance = m.allowance ∧ m.paid < t.index.toNat ∧
      t.index.toNat ≤ m.limit ∧ d ≤ cap then
    if walk m.tab m.chain d t.preimage = m.checkpoint then
      some {m with paid := t.index.toNat, checkpoint := t.preimage, worker := m.worker.earn d}
    else none
  else none

theorem redeem_exact (m : Meter) (seed : Hash256) (i : UInt32) (cap : Nat)
    (prev : m.checkpoint = word m.tab m.chain seed m.limit m.paid)
    (lo : m.paid < i.toNat) (hi : i.toNat ≤ m.limit) (bound : i.toNat - m.paid ≤ cap) :
    let w := word m.tab m.chain seed m.limit i.toNat
    redeem m ⟨m.tab,m.allowance,i,w⟩ cap =
      some {m with paid := i.toNat, checkpoint := w, worker := m.worker.earn (i.toNat - m.paid)} := by
  simp only [redeem, lo, hi, bound, chain_exact _ _ _ _ _ _ (Nat.le_of_lt lo) hi, prev,
    and_self, ↓reduceIte]

theorem replay_rejected (m m' : Meter) (t : Tick) (cap : Nat) (ok : redeem m t cap = some m') :
    ∀ cap', redeem m' t cap' = none := by
  intro cap'
  unfold redeem at ok
  dsimp only at ok
  split at ok
  · split at ok
    · cases ok
      simp [redeem]
    · cases ok
  · cases ok

end PayWord

/-! ## Delay-tolerant transfer

A receipt signs the next custodian, transfer sequence and complete packet.
The retained copy survives disconnection, wrong receipts, and retries.
The receiver is responsible for durable storage before signing. -/
structure Custody where
  destination : Hash256
  sequenceNo : UInt64
  packet : Hornet.Packet

@[expose] def Custody.statement (c : Custody) : Hash256 :=
  keccak256Bytes ⟨(hashBytes c.destination ++ leBytes 8 c.sequenceNo.toNat ++
    c.packet.header ++ c.packet.body).toArray⟩

@[expose] def custodyTransfer (verify : Hash256 → Hash256 → ByteArray → Bool)
    (c : Custody) (acks : List ByteArray) : Option Custody :=
  if acks.any (verify c.destination c.statement) then none else some c

theorem custodyTransfer_no_packet_drop_before_ack
    (verify : Hash256 → Hash256 → ByteArray → Bool) (c : Custody) (acks : List ByteArray) :
    custodyTransfer verify c acks = some c ↔
      ∀ ack ∈ acks, verify c.destination c.statement ack = false := by
  simp [custodyTransfer]

theorem custodyTransfer_disconnect (verify : Hash256 → Hash256 → ByteArray → Bool)
    (c : Custody) : custodyTransfer verify c [] = some c := by
  simp [custodyTransfer]


end Aurora.Protocol.Transport
