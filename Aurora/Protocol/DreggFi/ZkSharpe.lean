module
/-
Copyright (c) 2026. All rights reserved.
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/

public import Aurora.Protocol.DreggFi.DarkVenues
public import Aurora.Protocol.DreggFi.InceptionPortfolio
public import Aurora.Protocol.DreggFi.SharpeStats
public import Aurora.Protocol.Custody.JortsAndPir
public import Aurora.Proof.PresSquares.Receiver

set_option autoImplicit false

public section

namespace Aurora.Protocol.DreggFiSpine

open Aurora.Prelude
open Aurora.Protocol.CustodyAndDreggFi
open Aurora.Exec.KeccakDuplexMerkle (hash256ToBytes)
open Aurora.Proof.PresSquares

/-!
The adapter pins the inception registry entry, evaluation horizon, policy and
each epoch's finalized frame. It authenticates unique snapshots per stable
identity, using a common numeraire after fees, with external contributions
and withdrawals metered separately. This version admits closed periods only.
A vault opened off registry, a fabricated exchange attestation or an oracle
that misreports transfers is outside the scope of the roster reduction.

The public statement carries roots and marks. Exchange identities, balances,
positions, paths, denominators and returns belong to the private witness.
The presentation specifies the checked relation a proof backend must realize.
-/

structure SharpeFrame (m : Nat) where
  marks : Fin m → Nat
  chainRoot : Hash256
  chainDepth : Nat
  pqtlsnRoot : Hash256
  pqtlsnDepth : Nat
  externalDeposits : Nat
  externalWithdrawals : Nat

structure SharpeStatement (m : Nat) where
  anchor : InceptionPortfolioAnchor
  stop : Nat
  limits : SharpeLimits
  frame : Nat → SharpeFrame m

/-- An authenticated body in the strategy's reporting currency. Include
gross assets and debt separately so that negative equity survives aggregation.
The adapter normalizes the signed response to two fixed-width records. -/
structure ExchangeEquity where
  fingerprint : Hash256
  assets : UInt64
  debt : UInt64
  opening : PqtlsnOpening 64

@[expose] def exchangeReport (e : Nat) (fp : Hash256) (assets debt : UInt64) :
    Fin 64 → UInt8 :=
  let bs := hash256ToBytes fp ++ hash256ToBytes ⟨0x455155495459,UInt64.ofNat e,assets,debt⟩
  fun i => bs[i.val]?.getD 0

inductive EquityOpening (m : Nat) where
  | vault (account : Account m) (path : List MerkleStep256)
  | cex (report : ExchangeEquity) (path : List MerkleStep256)

variable {m : Nat}

@[expose] def EquityOpening.identity : EquityOpening m → ManagedAccount
  | .vault s _ => .bonsai s.vault.vaultId
  | .cex r _ => .exchange r.fingerprint

@[expose] def EquityOpening.equity (marks : Fin m → Nat) : EquityOpening m → Int
  | .vault s _ =>
    (markedAssets marks s.cash s.collateral : Int) - (markedDebt marks s.debt : Int)
  | .cex r _ => (r.assets.toNat : Int) - (r.debt.toNat : Int)

/-- The fixed tree depth prevents accepting an internal hash as a leaf. On
vault rows enforce the two-limb amount domain before hashing. On exchange
rows verify the prior commitment before inspecting the opened body.
The authorization header, API key and session master stay hidden. -/
@[expose] def EquityOpening.check (H : Compress) (e : Nat) (f : SharpeFrame m) :
    EquityOpening m → Bool
  | .vault s path =>
    decide (path.length = f.chainDepth) && wireAccount s && accountOk H s &&
      verifyMerklePath256 H (commitBonsaiVault H s.vault) f.chainRoot path
  | .cex r path =>
    decide (path.length = f.pqtlsnDepth ∧ e < u64Ceiling) &&
      verifyMerklePath256 H (r.opening.commitment H) f.pqtlsnRoot path &&
      decide (∀ i, pqtlsnCrypt H r.opening.bodyKey r.opening.bodyCt i =
        exchangeReport e r.fingerprint r.assets r.debt i)

theorem EquityOpening.vault_authenticated (H : Compress) (e : Nat) (f : SharpeFrame m)
    (s : Account m) (p : List MerkleStep256)
    (ok : EquityOpening.check H e f (.vault s p) = true) :
    p.length = f.chainDepth ∧ wireAccount s = true ∧ s.vault.portfolioDigest = portfolioRoot H s ∧
    computeMerkleRoot256 H (commitBonsaiVault H s.vault) p = f.chainRoot := by
  simp only [EquityOpening.check, Bool.and_eq_true, decide_eq_true_eq, accountOk,
    verifyMerklePath256, verifyMerklePath, beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

/-- Adding a multiple of 2^128 to any asset amount cannot extend the opening,
even if its low two limbs still yield exactly the registered digest. -/
theorem EquityOpening.vault_overflow_rejected (H : Compress) (e : Nat) (f : SharpeFrame m)
    (s : Account m) (p : List MerkleStep256) (i : Fin m)
    (large : 2^128 ≤ s.cash i ∨ 2^128 ≤ s.collateral i ∨ 2^128 ≤ s.debt i) :
    EquityOpening.check H e f (.vault s p) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have wire := (EquityOpening.vault_authenticated H e f s p ok).2.1
  rw [wireAccount, decide_eq_true_eq] at wire
  obtain ⟨hc,hp,hd⟩ := wire.2.2.2.2 i
  rcases large with h | h | h
  · exact Nat.not_lt_of_ge h hc
  · exact Nat.not_lt_of_ge h hp
  · exact Nat.not_lt_of_ge h hd

theorem EquityOpening.exchange_authenticated (H : Compress) (e : Nat) (f : SharpeFrame m)
    (r : ExchangeEquity) (p : List MerkleStep256)
    (ok : EquityOpening.check H e f (.cex r p) = true) :
    p.length = f.pqtlsnDepth ∧ e < u64Ceiling ∧
    computeMerkleRoot256 H (r.opening.commitment H) p = f.pqtlsnRoot ∧
    pqtlsnCrypt H r.opening.bodyKey r.opening.bodyCt =
      exchangeReport e r.fingerprint r.assets r.debt := by
  simp only [EquityOpening.check, Bool.and_eq_true, decide_eq_true_eq, verifyMerklePath256,
    verifyMerklePath, beq_iff_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,funext ok.2⟩

structure EquitySnapshot (m : Nat) where
  epoch : Nat
  accounts : List (EquityOpening m)

@[expose] def EquitySnapshot.identities (s : EquitySnapshot m) :=
  s.accounts.map EquityOpening.identity

@[expose] def EquitySnapshot.netEquity (x : SharpeStatement m) (s : EquitySnapshot m) :=
  (s.accounts.map (EquityOpening.equity (x.frame s.epoch).marks)).sum

@[expose] def EquitySnapshot.check (H : Compress) (x : SharpeStatement m)
    (ids : List ManagedAccount) (s : EquitySnapshot m) :=
  let f := x.frame s.epoch
  decide (s.identities = ids ∧ f.externalDeposits = 0 ∧ f.externalWithdrawals = 0 ∧
    ∀ j, 0 < f.marks j) && s.accounts.all (EquityOpening.check H s.epoch f)

/-- Opening the roster once suffices. Every epoch must include the very
same ordered identities, including accounts with debt or zero balance. -/
structure ZkSharpeCert (m : Nat) where
  ids : List ManagedAccount
  history : List (EquitySnapshot m)
  scale : Nat
  returns : List Int
  varianceUpper : Nat

@[expose] def SharpeStatement.epochs (x : SharpeStatement m) :=
  List.range' x.anchor.inception.toNat (x.stop + 1 - x.anchor.inception.toNat)

@[expose] def checkZkSharpeCert (H : Compress) (x : SharpeStatement m) (w : ZkSharpeCert m) :=
  decide (x.anchor.opening H w.ids = x.anchor.root ∧ w.ids.head? = some (.bonsai x.anchor.master) ∧
    w.ids.Nodup ∧ x.anchor.inception.toNat ≤ x.stop ∧ x.stop < u64Ceiling ∧
    w.history.map EquitySnapshot.epoch = x.epochs) &&
  w.history.all (EquitySnapshot.check H x w.ids) &&
  checkSharpeStats x.limits (w.history.map (EquitySnapshot.netEquity x))
    w.scale w.returns w.varianceUpper

/-- A verifier can use `epoch` for an absolute epoch or `snapshot` to reason
about an arbitrary element of the series supplied to the moment checker. -/
structure VerifiedTrackRecord (H : Compress) (x : SharpeStatement m)
    (w : ZkSharpeCert m) : Prop where
  opening : x.anchor.opening H w.ids = x.anchor.root
  master : w.ids.head? = some (.bonsai x.anchor.master)
  distinct : w.ids.Nodup
  horizon : x.anchor.inception.toNat ≤ x.stop ∧ x.stop < u64Ceiling
  contiguous : w.history.map EquitySnapshot.epoch = x.epochs
  epoch : ∀ e, x.anchor.inception.toNat ≤ e → e ≤ x.stop →
    ∃ s ∈ w.history, s.epoch = e
  snapshot : ∀ s ∈ w.history, s.identities = w.ids ∧
    (x.frame s.epoch).externalDeposits = 0 ∧ (x.frame s.epoch).externalWithdrawals = 0 ∧
    (∀ j, 0 < (x.frame s.epoch).marks j) ∧
    ∀ a ∈ s.accounts, EquityOpening.check H s.epoch (x.frame s.epoch) a = true
  bounds : SharpeBounds x.limits (w.history.map (EquitySnapshot.netEquity x)) w.scale w.returns
  varianceUpper : varianceNumerator w.returns ≤ (w.varianceUpper : Int)

theorem zkSharpe_trackRecord_sound {H : Compress} {x : SharpeStatement m} {w : ZkSharpeCert m}
    (ok : checkZkSharpeCert H x w = true) : VerifiedTrackRecord H x w := by
  simp only [checkZkSharpeCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    EquitySnapshot.check] at ok
  obtain ⟨⟨⟨root, master, dup, start, stop, epochs⟩, each⟩, stats⟩ := ok
  obtain ⟨bounds, upper⟩ := checkSharpeStats_sound _ _ _ _ _ stats
  refine ⟨root,master,dup,⟨start,stop⟩,epochs,?_,?_,bounds,upper⟩
  · intro e lower upper
    refine List.mem_map.mp (show e ∈ w.history.map EquitySnapshot.epoch from ?_)
    rw [epochs, SharpeStatement.epochs, List.mem_range'_1,
      Nat.add_sub_of_le (Nat.le_succ_of_le start)]
    exact ⟨lower,Nat.lt_succ_of_le upper⟩
  · intro s hs
    obtain ⟨⟨ids, deposit, withdraw, marks⟩, auth⟩ := each s hs
    exact ⟨ids,deposit,withdraw,marks,auth⟩

/-- For the *actual* enrollment and witness, either every epoch shows the
original roster, or the two roster computations supply a concrete pair of
distinct compression inputs with the same output. No injectivity axiom. -/
theorem zkSharpe_no_survivorship_cherrypick {H : Compress} {x : SharpeStatement m}
    {w : ZkSharpeCert m} {original : List ManagedAccount}
    (enrolled : x.anchor.opening H original = x.anchor.root)
    (ok : checkZkSharpeCert H x w = true) :
    ((∀ s ∈ w.history, s.identities = original) ∧
      ∀ e, x.anchor.inception.toNat ≤ e → e ≤ x.stop →
        ∃ s ∈ w.history, s.epoch = e ∧ s.identities = original ∧
          ∀ a ∈ s.accounts, EquityOpening.check H e (x.frame e) a = true) ∨
    CollisionBetween H (x.anchor.calls H original) (x.anchor.calls H w.ids) := by
  have record := zkSharpe_trackRecord_sound ok
  rcases inceptionRoot_binding H x.anchor original w.ids (enrolled.trans record.opening.symm)
      with same | collision
  · refine .inl ⟨fun s hs => (record.snapshot s hs).1.trans same.symm, ?_⟩
    intro e lower upper
    obtain ⟨s,hs,h⟩ := record.epoch e lower upper
    subst e
    have facts := record.snapshot s hs
    exact ⟨s,hs,rfl,facts.1.trans same.symm,facts.2.2.2.2⟩
  · exact .inr collision

/-- As for vault commitments, instantiate H with `defaultCompress256` for Keccak. -/
@[expose] def sharpePresentation (H : Compress) (n : Nat) : PresObj where
  Stmt := SharpeStatement n
  Wit _ := ZkSharpeCert n
  Meaning x := ∃ w, checkZkSharpeCert H x w = true

@[expose] def sharpeRealization (H : Compress) (n : Nat) : Realizes (sharpePresentation H n) where
  valid x w := checkZkSharpeCert H x w = true
  exactMeaning _ := Iff.rfl

theorem sharpeReceiver_sound (H : Compress) {Q : PresObj} (q : Realizes Q)
    (x : SharpeStatement m) (y : Q.Stmt) (pull : Q.Wit y → Option (ZkSharpeCert m))
    (verified : Pulls (sharpeRealization H m) q x y pull) (accepted : Q.Meaning y) :
    ∃ w, VerifiedTrackRecord H x w := by
  obtain ⟨w,hw⟩ := verified.meaning accepted
  exact ⟨w,zkSharpe_trackRecord_sound hw⟩

/-! ## Mixed, non-vacuous record

The strategy holds one vault and a losing exchange sub-account. The two
returns are 10% and 0%, exactly on the population Sharpe hurdle of 1.
Use singleton Merkle trees so the example works for every compression
function without reducing Keccak in the kernel. -/

@[expose] def sharpeExampleVault (H : Compress) (e : Nat) : Account 1 :=
  let v : BonsaiVault := ⟨7, ⟨default, ⟨1,0,0,0⟩, ⟨2,0,0,0⟩⟩, default, default,
    0, 0, 0, ⟨UInt64.ofNat e,0,0,0⟩⟩
  refresh H ⟨v, fun _ => if e = 0 then 120 else 130, fun _ => 0, fun _ => 0, e, 0, 0⟩

@[expose] def sharpeExampleExchange (H : Compress) (e : Nat) : ExchangeEquity :=
  let key := derivePqtlsnScopeKey H ⟨UInt64.ofNat e,1,0,0⟩ .sseBody
  ⟨default, 0, 20, ⟨default, pqtlsnCrypt H key (exchangeReport e default 0 20), key⟩⟩

@[expose] def sharpeExampleSnapshot (H : Compress) (e : Nat) : EquitySnapshot 1 :=
  ⟨e, [.vault (sharpeExampleVault H e) [], .cex (sharpeExampleExchange H e) []]⟩

@[expose] def sharpeExampleStatement (H : Compress) : SharpeStatement 1 where
  anchor := ⟨default, 0, 7, inceptionRoot H default 0 7 [.bonsai 7,.exchange default]⟩
  stop := 2
  limits := ⟨0,10000,0,100⟩
  frame e := ⟨fun _ => 1, commitBonsaiVault H (sharpeExampleVault H e).vault, 0,
    (sharpeExampleExchange H e).opening.commitment H, 0, 0, 0⟩

@[expose] def sharpeExampleCert (H : Compress) : ZkSharpeCert 1 :=
  ⟨[.bonsai 7,.exchange default], [sharpeExampleSnapshot H 0,sharpeExampleSnapshot H 1,
    sharpeExampleSnapshot H 2], 10, [1,0], 1⟩

private theorem sharpeExample_epoch (H : Compress) (e : Nat) (he : e < u64Ceiling) :
    EquitySnapshot.check H (sharpeExampleStatement H) (sharpeExampleCert H).ids
      (sharpeExampleSnapshot H e) = true := by
  unfold EquitySnapshot.check
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨rfl,rfl,rfl,fun _ => Nat.zero_lt_one⟩, ?_⟩
  simp only [sharpeExampleSnapshot, List.all_cons, List.all_nil, Bool.and_true,
    EquityOpening.check, Bool.and_eq_true, decide_eq_true_eq,
    verifyMerklePath256, verifyMerklePath, beq_iff_eq]
  have wire : wireAccount (sharpeExampleVault H e) = true := by
    rw [wireAccount, decide_eq_true_eq]
    refine ⟨by decide, Nat.lt_trans he (by decide : u64Ceiling < 2^128),
      Nat.two_pow_pos _, Nat.two_pow_pos _, fun _ => ?_⟩
    refine ⟨?_,Nat.two_pow_pos _,Nat.two_pow_pos _⟩
    change (if e = 0 then 120 else 130) < 2^128
    split <;> decide
  refine ⟨⟨⟨⟨rfl,wire⟩, accountOk_refresh _ _⟩, rfl⟩, ⟨⟨⟨rfl,he⟩,rfl⟩,?_⟩⟩
  intro i
  exact congrFun (pqtlsnCrypt_involutive _ _ _) i

theorem sharpeExample_accepted (H : Compress) :
    checkZkSharpeCert H (sharpeExampleStatement H) (sharpeExampleCert H) = true := by
  rw [checkZkSharpeCert, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨rfl,rfl,?_,?_,?_,rfl⟩,?_⟩,?_⟩
  · change [ManagedAccount.bonsai 7, .exchange default].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_self, reduceCtorEq]
  · exact Nat.zero_le _
  · exact (by decide : 2 < u64Ceiling)
  · change [sharpeExampleSnapshot H 0,sharpeExampleSnapshot H 1,sharpeExampleSnapshot H 2].all
      (EquitySnapshot.check H (sharpeExampleStatement H) (sharpeExampleCert H).ids) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨sharpeExample_epoch H 0 (by decide),
      sharpeExample_epoch H 1 (by decide), sharpeExample_epoch H 2 (by decide)⟩
  · simp only [sharpeExampleCert, List.map_cons, List.map_nil, EquitySnapshot.netEquity,
      sharpeExampleSnapshot, sharpeExampleStatement, EquityOpening.equity, sharpeExampleVault,
      sharpeExampleExchange, refresh]
    decide

theorem verifiedTrackRecord_witness (H : Compress) :
    VerifiedTrackRecord H (sharpeExampleStatement H) (sharpeExampleCert H) :=
  zkSharpe_trackRecord_sound (sharpeExample_accepted H)

/-- A real witness can traverse the identity receiver without a hypothetical
proof of validity. Implemented backends replace this identity pullback. -/
theorem sharpeReceiver_witness (H : Compress) :
    ∃ w, VerifiedTrackRecord H (sharpeExampleStatement H) w := by
  refine sharpeReceiver_sound H (sharpeRealization H 1) _ (sharpeExampleStatement H)
    some (fun w h => ⟨w,rfl,h⟩) ?_
  exact ⟨_,sharpeExample_accepted H⟩

/-- Exercise the collision branch. If compression collapses every input,
deleting a third, losing account can actually pass the complete checker.
The reduction localizes a collision to the two concrete roster traces. -/
theorem sharpeOmittedAccount_collision :
    let H := constZeroCompress256
    let x := sharpeExampleStatement H
    let w := sharpeExampleCert H
    let original : List ManagedAccount := [.bonsai 7,.exchange default,.exchange ⟨1,0,0,0⟩]
    checkZkSharpeCert H x w = true ∧
      CollisionBetween H (x.anchor.calls H original) (x.anchor.calls H w.ids) := by
  intro H x w original
  have ok : checkZkSharpeCert H x w = true := sharpeExample_accepted H
  refine ⟨ok, ?_⟩
  rcases zkSharpe_no_survivorship_cherrypick (original := original) rfl ok with good | bad
  · have same := good.1 (sharpeExampleSnapshot H 0) List.mem_cons_self
    exact False.elim ((by decide : (2 : Nat) ≠ 3) (congrArg List.length same))
  · exact bad

end Aurora.Protocol.DreggFiSpine

end
