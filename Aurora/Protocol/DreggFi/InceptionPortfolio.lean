module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.VaultAndBdlop

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude

/-- Persistent registry IDs survive balance updates. The exchange fingerprint
includes the venue and stable sub-account, independent of rotating API keys. -/
inductive ManagedAccount where
  | bonsai (vaultId : UInt64)
  | exchange (fingerprint : Hash256)
  deriving DecidableEq, Repr

/-- Public ledger entry recorded once before observing performance.
Its master is also the first vault of the private, duplicate-free roster. -/
structure InceptionPortfolioAnchor where
  strategy : Hash256
  inception : UInt64
  master : UInt64
  root : Hash256
  deriving DecidableEq, Repr

@[expose] def ManagedAccount.domain : ManagedAccount → Hash256
  | .bonsai i => ⟨0x5641554c54,i,0,0⟩
  | .exchange _ => ⟨0x434558,0,0,0⟩

@[expose] def ManagedAccount.payload : ManagedAccount → Hash256
  | .bonsai _ => default
  | .exchange f => f

private theorem managedAccount_eq {a b : ManagedAccount}
    (h : a.domain = b.domain) (g : a.payload = b.payload) : a = b := by
  cases a <;> cases b <;>
    simp only [ManagedAccount.domain, ManagedAccount.payload, Hash256.mk.injEq] at h g
  · exact congrArg _ h.2.1
  · exact False.elim ((by decide : (0x5641554c54 : UInt64) ≠ 0x434558) h.1)
  · exact False.elim ((by decide : (0x434558 : UInt64) ≠ 0x5641554c54) h.1)
  · exact congrArg _ g

/-- Hash even the terminator. A different-length opening must now exhibit a
compression collision, including when it runs out of leaves at the first key. -/
@[expose] def rosterRoot (H : Compress) (ids : List ManagedAccount) : Hash256 :=
  ids.foldr (fun a root => H a.domain (H a.payload root)) (H default default)

/-- The collision witness uses a second linear fold which records the calls
alongside each suffix digest. The ordinary verifier does not allocate this log. -/
@[expose] def traceRoster (H : Compress) (ids : List ManagedAccount) :
    Hash256 × List (Hash256 × Hash256) :=
  ids.foldr (fun a acc =>
    let body := H a.payload acc.1
    (H a.domain body, (a.domain,body) :: (a.payload,acc.1) :: acc.2))
    (H default default, [(default,default)])

theorem traceRoster_root (H : Compress) (ids : List ManagedAccount) :
    (traceRoster H ids).1 = rosterRoot H ids := by
  induction ids with
  | nil => rfl
  | cons a ids ih =>
    change H a.domain (H a.payload (traceRoster H ids).1) =
      H a.domain (H a.payload (rosterRoot H ids))
    rw [ih]

@[expose] def rosterCalls (H : Compress) (ids : List ManagedAccount) :=
  (traceRoster H ids).2

private theorem rosterCalls_cons (H : Compress) (a : ManagedAccount) (xs : List ManagedAccount) :
    rosterCalls H (a :: xs) =
      (a.domain,H a.payload (rosterRoot H xs)) :: (a.payload,rosterRoot H xs) ::
        rosterCalls H xs := by
  rw [← traceRoster_root]
  rfl

private theorem roster_domain_nonzero (a : ManagedAccount) : a.domain ≠ default := by
  intro h
  have e := congrArg Hash256.w0 h
  cases a with
  | bonsai => exact (by decide : (0x5641554c54 : UInt64) ≠ 0) e
  | exchange => exact (by decide : (0x434558 : UInt64) ≠ 0) e

private theorem rosterBinding (H : Compress) (xs ys : List ManagedAccount)
    (same : rosterRoot H xs = rosterRoot H ys) :
    xs = ys ∨ CollisionBetween H (rosterCalls H xs) (rosterCalls H ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inl rfl
    | cons b bs =>
      rw [rosterCalls_cons]
      exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,
        .inl (Ne.symm (roster_domain_nonzero b)),same⟩
  | cons a xs ih =>
    rw [rosterCalls_cons]
    cases ys with
    | nil =>
      exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,
        .inl (roster_domain_nonzero a),same⟩
    | cons b bs =>
      rw [rosterCalls_cons]
      if dom : a.domain = b.domain then
        if pair : H a.payload (rosterRoot H xs) = H b.payload (rosterRoot H bs) then
          if ids : a.payload = b.payload then
            if tail : rosterRoot H xs = rosterRoot H bs then
              rcases ih bs tail with equal | bad
              · exact .inl (by rw [managedAccount_eq dom ids, equal])
              · exact .inr (bad.mono
                  (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
                  (fun _ hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
            else
              exact .inr ⟨_,_,_,_,List.mem_cons_of_mem _ List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self,.inr tail,pair⟩
          else
            exact .inr ⟨_,_,_,_,List.mem_cons_of_mem _ List.mem_cons_self,
              List.mem_cons_of_mem _ List.mem_cons_self,.inl ids,pair⟩
        else
          exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,.inr pair,same⟩
      else
        exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,.inl dom,same⟩

@[expose] def inceptionHeader (H : Compress) (strategy : Hash256) (epoch master : UInt64) :=
  H ⟨0x414c504841,1,epoch,master⟩ strategy

@[expose] def inceptionRoot (H : Compress) (strategy : Hash256) (epoch master : UInt64)
    (ids : List ManagedAccount) :=
  H (inceptionHeader H strategy epoch master) (rosterRoot H ids)

/-- Enrollment consumes the registry's complete list for the strategy. The
ledger must authenticate its completeness and prevent retroactive enrollment.
A private proof cannot identify an account hidden from that registry. -/
@[expose] def enrollPortfolio (H : Compress) (strategy : Hash256) (epoch master : UInt64)
    (ids : List ManagedAccount) : Option InceptionPortfolioAnchor :=
  if ids.head? = some (.bonsai master) ∧ ids.Nodup then
    some ⟨strategy, epoch, master, inceptionRoot H strategy epoch master ids⟩
  else none

@[expose] def InceptionPortfolioAnchor.opening (a : InceptionPortfolioAnchor)
    (H : Compress) (ids : List ManagedAccount) :=
  inceptionRoot H a.strategy a.inception a.master ids

/-- Only calls which depend on the roster are needed for the reduction. -/
@[expose] def InceptionPortfolioAnchor.calls (a : InceptionPortfolioAnchor)
    (H : Compress) (ids : List ManagedAccount) :=
  (inceptionHeader H a.strategy a.inception a.master,rosterRoot H ids) :: rosterCalls H ids

theorem inceptionRoot_binding (H : Compress) (a : InceptionPortfolioAnchor)
    (xs ys : List ManagedAccount)
    (same : a.opening H xs = a.opening H ys) :
    xs = ys ∨ CollisionBetween H (a.calls H xs) (a.calls H ys) := by
  if h : rosterRoot H xs = rosterRoot H ys then
    rcases rosterBinding H xs ys h with eq | bad
    · exact .inl eq
    · exact .inr (bad.mono (fun _ hp => List.mem_cons_of_mem _ hp)
        (fun _ hp => List.mem_cons_of_mem _ hp))
  else
    exact .inr ⟨_,_,_,_,List.mem_cons_self,List.mem_cons_self,.inr h,same⟩

theorem enrolledPortfolio_opens {H : Compress} {strategy : Hash256} {epoch master : UInt64}
    {ids : List ManagedAccount} {a : InceptionPortfolioAnchor}
    (ok : enrollPortfolio H strategy epoch master ids = some a) :
    a.opening H ids = a.root ∧ ids.head? = some (.bonsai a.master) ∧ ids.Nodup ∧
    a.strategy = strategy ∧ a.inception = epoch ∧ a.master = master := by
  unfold enrollPortfolio at ok
  split at ok
  · next h =>
    cases ok
    exact ⟨rfl,h.1,h.2,rfl,rfl,rfl⟩
  · cases ok

theorem inceptionDuplicate_rejected (H : Compress) (strategy : Hash256) (epoch master : UInt64) :
    enrollPortfolio H strategy epoch master [.bonsai master,.bonsai master] = none := by
  unfold enrollPortfolio
  split
  · next h => exact False.elim ((List.nodup_cons.mp h.2).1 List.mem_cons_self)
  · rfl

end Aurora.Protocol.DreggFiSpine

end
