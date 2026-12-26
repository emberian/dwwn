/-
Released under the GNU Affero General Public License v3.0 (AGPL-3.0) as described in LICENSE.
-/
import Svm.Exec.Runtime

/-!
Run in ar-lean-svm (tested at 1a8ed54) on the same vault and SPL images
and the AVT2 capture produced by tools/check_agave_vault.rs.

    lake build Svm.Exec.Runtime
    lake env lean --run /path/to/CheckAgaveVault.lean vault.so run.avt spl_token_2022-11.0.0.so

The replay begins with native SystemProgram::CreateAccount. The other
accounts come from signed LiteSVM setup transactions. Each new pre-state
must equal the previous writeback. executeTopLevel handles loader checks,
parameter serialization, syscalls, CPI dispatch and account writeback.
Svm.Exec.Runtime selects proved refinements of the same specification.
It does not authenticate transaction signatures. LiteSVM covers that layer.
-/

open Svm

/-- Public key for the SPL Token-2022 program. -/
private def tokenId : Pubkey :=
  ⟨ByteArray.mk #[6,221,246,225,238,117,143,222,24,66,93,188,228,108,205,218,
    182,26,252,77,131,185,13,39,254,189,249,40,216,161,139,252], rfl⟩

/-- Rebuild the cached upgradeable loader account header. The program
record and program-data address come directly from the signed capture. -/
private def programData (elf : ByteArray) : Account :=
  let header := LoaderState.encode (.programData 1 none)
  ⟨10000000000, header ++ Bytes.zeros (programdataMetadataSize - header.size) ++ elf,
    .bpfLoaderUpgradeable, false⟩

private def features : List (String × FeatureSet) :=
  [("flat", .none),
   ("segmented", .ofList [.virtual_address_space_adjustments]),
   ("direct", .ofList [.virtual_address_space_adjustments, .account_data_direct_mapping,
     .direct_account_pointers_in_program_input, .provide_instruction_data_offset_in_vm_r2])]

private structure Entry where
  key : Pubkey
  writable : Bool
  signer : Bool
  pre : Account
  post : Account
  deriving Inhabited

private structure Packet where
  data : ByteArray
  entries : Array Entry
  deriving Inhabited

section
open Svm.Bincode Svm.Bincode.Rd

private def blob (maxSize : Nat) : Read ByteArray := do
  let n ← u64
  guard (n ≤ maxSize)
  (·.take n)

private def readAccount : Read Account := do
  let lamports ← u64
  let owner ← key
  let executable ← flag
  return ⟨lamports, ← blob maxPermittedDataLength, owner, executable⟩

private def readEntry : Read Entry := do
  return ⟨← key, ← flag, ← flag, ← readAccount, ← readAccount⟩

private def readPacket : Read Packet := do
  let data ← blob 1232
  let entries ← vec 8 readEntry
  guard (entries.size = 8 ∧ data.size ≥ 8)
  return ⟨data, entries⟩

private def readCapture : Read (Pubkey × Array Packet) := do
  let magic ← (·.take 4)
  guard (magic = "AVT2".toUTF8)
  let pid ← key
  let packets ← vec 128 readPacket
  let rd ← get
  guard (rd.pos = rd.b.size ∧ packets.size > 0)
  return (pid, packets)
end

private def sameAccount (a b : Account) : Bool :=
  a.lamports == b.lamports && a.owner == b.owner &&
  a.executable == b.executable && a.data == b.data

private def assertState (label : String) (actual expected : Array Account) : IO Unit := do
  unless actual.size = expected.size do throw (IO.userError s!"{label} account count")
  for i in [0:expected.size] do
    unless sameAccount actual[i]! expected[i]! do throw (IO.userError s!"{label} account {i} differs")

private def environment (f : FeatureSet) (tokenElf : ByteArray) (token : Entry) : IO ExecEnv := do
  unless token.key = tokenId ∧ token.pre.owner = Pubkey.bpfLoaderUpgradeable ∧ token.pre.executable do
    throw (IO.userError "expected Token-2022 under the upgradeable loader")
  let some (.program pd) := LoaderState.decode token.pre.data
    | throw (IO.userError "missing program data account")
  return { features := f, sysvars := {}, epochStakes := .unavailable, slot := 3
           executables := #[(pd, programData tokenElf)] }

private def unfunded : Account := ⟨0, .empty, .systemProgram, false⟩

/-- SHA-256 of the complete Token-2022 v11 binary bundled by LiteSVM 0.18.3.
The upgradeable program account contains only a pointer, so compare the
separately supplied program image before replaying any packet. -/
private def tokenImageDigest : ByteArray :=
  ⟨#[0x49,0x5e,0x9d,0x76,0x80,0xdd,0x55,0x5c,0xb1,0x26,0xa6,0xa8,0xe5,0x46,0x4a,0xf5,
     0xbe,0x9b,0x01,0xf0,0x2f,0x2c,0xd7,0x06,0x34,0x35,0x27,0x22,0xd2,0x2e,0x3c,0xad]⟩

private def validStateSize (size : Nat) : Bool := size == 2560 || size == 4096

private def slots (size : Nat) : Nat := (size - 512) / 512

private def freshVault (env : ExecEnv) (program : Pubkey) (state : Entry) : IO Account := do
  let n := state.pre.lamports
  unless n > 0 ∧ validStateSize state.pre.data.size do throw (IO.userError "invalid fresh vault size or balance")
  let payer : Pubkey := ⟨ByteArray.mk (Array.replicate 32 42), rfl⟩
  let t : TxnCtx := {
    keys := #[payer, state.key, .systemProgram]
    accounts := #[⟨n + 1000000, .empty, .systemProgram, false⟩,
      unfunded, ⟨1, .empty, .nativeLoader, true⟩] }
  let data := (System.Instruction.createAccount n state.pre.data.size program).encode
  let ix : InstrInfo := ⟨2, #[⟨0,0,true,true⟩, ⟨1,1,true,true⟩], data⟩
  let out := executeTopLevel env t ix 200000 0
  let created := out.txn.accounts[1]!
  unless out.result = .ok () ∧ sameAccount created state.pre ∧ created.data = Bytes.zeros state.pre.data.size do
    throw (IO.userError s!"SystemProgram::CreateAccount {repr out.result} or wrong initial state")
  return created

private def accounts (env : ExecEnv) (program : Pubkey) (elf : ByteArray) (p : Packet) :
    IO TxnCtx := do
  let e := p.entries
  let state ← freshVault env program e[0]!
  let keys := (e.map Entry.key).push program
  unless keys.toList.Nodup do throw (IO.userError "duplicate account key in positive capture")
  let pre := (e.map Entry.pre).set! 0 state
  let ms := pre[6]!.data
  unless pre[6]!.owner = tokenId ∧ ms.size = 355 ∧ ms.extract 0 3 = ByteArray.mk #[2,3,1] ∧
      ms.extract 3 35 = keys[2]!.bytes ∧ ms.extract 35 67 = keys[1]!.bytes ∧
      ms.extract 67 99 ≠ keys[1]!.bytes ∧ ms.extract 67 99 ≠ keys[2]!.bytes do
    throw (IO.userError "expected initialized 2-of-3 multisig")
  unless pre[3]!.owner = tokenId ∧ pre[3]!.data.extract 32 64 = keys[6]!.bytes ∧
      pre[5]!.owner = tokenId ∧ pre[5]!.data.extract 32 64 = ms.extract 67 99 do
    throw (IO.userError "wrong SPL vault or destination authority")
  return {keys, accounts := pre.push ⟨10000000000, elf, .bpfLoader, true⟩}

private def transferData (amount decimals : Nat) : ByteArray :=
  ByteArray.mk #[12] ++ Bytes.u64le amount ++ ByteArray.mk #[UInt8.ofNat decimals]

private def balance (t : TxnCtx) (idx : Nat) := loadLE t.accounts[idx]!.data 64 8

private def checkBalances (t u : TxnCtx) (n : Nat) : IO Unit := do
  unless n > 0 ∧ balance t 3 = balance u 3 + n ∧ balance t 5 + n = balance u 5 do
    throw (IO.userError "wrong SPL balance changes")

/-- The third key can recover the tokens with the owner without calling
the vault. Even granting the PDA signer privilege cannot move funds alone.
This tests the real SPL multisig program, independently of the vault ELF. -/
private def checkCustody (env : ExecEnv) (t : TxnCtx) : IO Unit := do
  let some peer := Pubkey.ofBytes? (t.accounts[6]!.data.extract 67 99)
    | throw (IO.userError "missing peer")
  let u := {t with keys := t.keys.push peer, accounts := t.accounts.push unfunded}
  let data := transferData 1 (loadLE t.accounts[4]!.data 44 1)
  let run (signers : Array Nat) :=
    let rows : Array InstrAccount :=
      #[⟨3,0,true,false⟩,⟨4,1,false,false⟩,⟨5,2,true,false⟩,⟨6,3,false,false⟩]
    let ix : InstrInfo := ⟨7, rows ++ signers.map (fun i => ⟨i,0,false,true⟩), data⟩
    executeTopLevel env u ix 200000 0
  let alone := run #[2]
  unless alone.result = .fail .missingRequiredSignature do
    throw (IO.userError s!"PDA alone {repr alone.result}")
  assertState "PDA alone" alone.txn.accounts u.accounts
  let both := run #[1,9]
  unless both.result = .ok () do throw (IO.userError s!"recovery {repr both.result}")
  checkBalances u both.txn 1

/-- Bonsai root in wire order. Aurora's pair compressor hashes exactly
64 little-endian bytes plus a single 0x01 domain byte before Keccak padding. -/
private def root (s : ByteArray) : ByteArray :=
  let H := fun (x y : ByteArray) => Crypto.Keccak256.hash ((x ++ y).push 1)
  let dom := Bytes.u64le 0x424f4e534149 ++ Bytes.u64le 1 ++ Bytes.zeros 16
  let keys := H (H dom (s.extract 48 80)) (H (s.extract 80 112) (s.extract 112 144))
  let state := H (s.extract 16 48) (s.extract 208 240)
  H (H keys state) (H (s.extract 144 176) (s.extract 176 208))

private def checkPins (t : TxnCtx) : IO Unit := do
  let s := t.accounts[0]!.data
  let ms := t.accounts[6]!.data
  let bump := loadLE s 8 8
  unless validStateSize s.size ∧ loadLE s 0 8 = 1 ∧ bump < 256 ∧
      derivePda t.keys[8]!.bytes #[t.keys[0]!.bytes] (some (UInt8.ofNat bump)) = some t.keys[2]!.bytes ∧
      s.extract 48 144 = ms.extract 3 99 ∧ s.extract 240 272 = root s do
    throw (IO.userError "bad PDA, custody keys or Bonsai commitment")
  for i in [0:4] do
    unless s.extract (272 + 32*i) (304 + 32*i) = t.keys[3+i]!.bytes do
      throw (IO.userError s!"wrong token key {i}")

private def budget : Nat := 1400000

private def instruction (p : Packet) : InstrInfo :=
  ⟨8, p.entries.mapIdx (fun i e => ⟨i,i,e.writable,e.signer⟩), p.data⟩

private def withData (t : TxnCtx) (i : Nat) (data : ByteArray) : TxnCtx :=
  {t with accounts := t.accounts.set! i { t.accounts[i]! with data }}

private def noSigner (ix : InstrInfo) (i : Nat) : InstrInfo :=
  {ix with accounts := ix.accounts.set! i { ix.accounts[i]! with isSigner := false }}

private def flipBit (b : ByteArray) (i : Nat) : ByteArray :=
  b.set! i (b.get! i ^^^ 1)

private def reject (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) (label : String)
    (err : InstrError) (called := false) : IO Unit := do
  let out := executeTopLevel env t ix budget 0
  unless out.result = .fail err do
    throw (IO.userError s!"{label} expected {repr err}, got {repr out.result} after {budget-out.cu} CU")
  let n := if called then 2 else 1
  unless out.txn.trace.size = n do throw (IO.userError s!"{label} unexpected CPI count")
  assertState label out.txn.accounts t.accounts

private def checkCpi (before after : TxnCtx) (d : ByteArray) : IO Unit := do
  let some entry := after.trace[1]? | throw (IO.userError "missing TransferChecked CPI")
  let ix := entry.instr
  let amount := loadLE d 8 8
  let decimals := loadLE d 16 8
  let roles := ix.accounts.map (fun a => (a.indexInTxn, a.isWritable, a.isSigner))
  let expected : Array (Nat × Bool × Bool) := #[(3,true,false),(4,false,false),(5,true,false),(6,false,false),
    (2,false,true),(1,false,true)]
  unless after.trace.size = 2 ∧ entry.stackHeight = 2 ∧ ix.programIdx = 7 ∧
      roles = expected ∧ ix.data = transferData amount decimals do
    throw (IO.userError "unexpected CPI data, privileges or target")
  checkBalances before after amount

private def checkpoint (before after : TxnCtx) (ix : InstrInfo) : IO Unit := do
  let s := before.accounts[0]!.data
  let u := after.accounts[0]!.data
  let d := ix.data
  let tag := loadLE d 0 8
  checkPins after
  if tag ≠ 1 then
    unless after.trace.size = 1 do throw (IO.userError "premature CPI")
  match tag with
  | 0 =>
    unless d.size = 144 ∧ u.extract 8 24 = d.extract 8 24 ∧ u.extract 24 48 = Bytes.zeros 24 ∧
        u.extract 144 240 = d.extract 24 120 ∧ u.extract 400 424 = d.extract 120 144 do
      throw (IO.userError "unexpected initialized fields")
  | 2 =>
    let i := loadLE d 8 8
    let start := 512 + i * 512
    unless d.size = 528 ∧ i < slots s.size ∧ u.extract start (start+512) = d.extract 16 528 ∧
        u.extract 0 424 = s.extract 0 424 ∧ loadLE u 424 8 = (loadLE s 424 8 ||| 2^i) do
      throw (IO.userError "invalid proof chunk write")
  | 3 =>
    unless d.size = 32 ∧ u.extract 400 424 = d.extract 8 32 ∧
        loadLE u 424 8 = 0 ∧ u.extract 0 400 = s.extract 0 400 do
      throw (IO.userError "invalid repin")
  | 1 =>
    unless d.size = 112 ∧ s.extract 240 272 = d.extract 24 56 ∧ u.extract 176 208 = d.extract 56 88 ∧
        loadLE s 24 8 + 1 = loadLE u 24 8 ∧ loadLE s 40 8 + 1 = loadLE u 40 8 ∧
        loadLE s 424 8 = 2 ^ slots s.size - 1 ∧ loadLE u 424 8 = 0 do
      throw (IO.userError "invalid settlement checkpoint")
    if s.size = 4096 then
      unless Crypto.Keccak256.hash (s.extract 2560 2680) = d.extract 56 88 do
        throw (IO.userError "unbound WHIR384 public pins")
    checkCpi before after d
  | _ => throw (IO.userError "unknown instruction")

/-- Use a current commitment even in overflow tests so the old-root guard
cannot mask a missing u64 overflow check. -/
private def rejections (env : ExecEnv) (t : TxnCtx) (ix : InstrInfo) : IO Unit := do
  let s := t.accounts[0]!.data
  let d := ix.data
  let bad := InstrError.invalidAccountData
  let noSig := InstrError.missingRequiredSignature
  reject env t (noSigner ix 1) "missing owner signature" noSig
  match loadLE d 0 8 with
  | 0 =>
    reject env t (noSigner ix 0) "unapproved initial state" noSig
    reject env t {ix with data := flipBit d 9} "out-of-range bump" bad
    let other := {t with accounts := t.accounts.modify 0 (fun a => {a with owner := .systemProgram})}
    reject env other ix "foreign state" bad
    reject env t {ix with accounts := ix.accounts.set! 5 ix.accounts[3]!} "duplicate record" bad
  | 3 => reject env t (noSigner ix 0) "unapproved claim" noSig
  | 1 =>
    reject env t {ix with data := flipBit d 17} "oversized decimals" bad
    reject env t {ix with data := flipBit d 55} "stale root" bad
    reject env t {ix with data := flipBit d 88} "unpinned claim" bad
    for off in [24,40] do
      let edge := storeLE64 s off 0xffffffffffffffff 8
      let current := root edge
      let altered := current.copySlice 0 edge 240 32
      reject env (withData t 0 altered) {ix with data := current.copySlice 0 d 24 32}
        s!"counter overflow at {off}" bad
    reject env (withData t 0 (flipBit s (512+1811))) ix "forged opening" (.custom 1)
    reject env t {ix with data := flipBit d 87} "unbound portfolio" (.custom 1)
    if s.size = 4096 then
      reject env (withData t 0 (flipBit s 2560)) ix "unbound WHIR384 pins" (.custom 1)
      reject env (withData t 0 (flipBit s (2680+975))) ix "forged WHIR384 opening" (.custom 1)
    -- Keep the entire public statement and proof valid. Exhausted token
    -- funds must reach the nested transfer and preserve all accounts.
    let empty := storeLE64 t.accounts[3]!.data 64 0 8
    reject env (withData t 3 empty) ix "insufficient funds" (.custom 1) true
  | _ => pure ()

private def checkLayout (elf token : ByteArray) (pid : Pubkey) (packets : Array Packet)
    (layout : String) (f : FeatureSet) : IO Unit := do
  unless deployable f elf true do throw (IO.userError "sBPFv3 deployment rejected")
  let first := packets[0]!
  let env ← environment f token first.entries[7]!
  let mut t ← accounts env pid elf first
  checkCustody env t
  let cycle := 2 + slots t.accounts[0]!.data.size
  let mut peak := 0
  let mut far := 0
  let mut moves := 0
  for h : i in [0:packets.size] do
    let p := packets[i]
    let ix := instruction p
    let tag := loadLE ix.data 0 8
    let phase := i % cycle
    let want := if phase = 0 then (if i = 0 then 0 else 3) else if phase + 1 = cycle then 1 else 2
    unless tag = want ∧ p.entries.map Entry.key = t.keys.extract 0 8 ∧
        ix.accounts[2]!.isSigner = false do throw (IO.userError s!"invalid packet {i}")
    assertState s!"{layout} pre {i}" (t.accounts.extract 0 8) (p.entries.map Entry.pre)
    let .ok ser := serializeParameters (.ofFeatures f) t ix false
      | throw (IO.userError "parameter serialization failed")
    let offset := ser.instrDataAddr - inputRegionStart.toNat
    let expected := p.entries.foldl (init := 16) fun n e => n + 10336 + Bytes.alignUp e.pre.data.size 8
    unless offset = expected ∧ offset > 32767 do throw (IO.userError "wrong account stride")
    far := max far offset
    if i ≤ cycle then rejections env t ix
    let out := executeTopLevel env t ix budget 0
    unless out.result = .ok () do
      throw (IO.userError s!"{layout} packet {i} (tag {tag}) {repr out.result}, used {budget-out.cu} CU")
    assertState s!"{layout} post {i}" out.txn.accounts ((p.entries.map Entry.post).push t.accounts[8]!)
    checkpoint t out.txn ix
    if tag = 1 then IO.println s!"{layout} CPI amount {loadLE ix.data 8 8}, {budget-out.cu} CU"
    peak := max peak (budget-out.cu)
    t := {out.txn with trace := #[], returnData := {}, resizeDelta := 0}
    if tag = 0 then
      reject env t ix "double initialization" .invalidAccountData
    if tag = 1 then
      moves := moves + 1
      reject env t ix "settlement replay" .invalidAccountData
  unless moves ≥ 2 ∧ packets.size = cycle * moves do throw (IO.userError "incomplete vault replay")
  IO.println s!"{layout} System create, {packets.size} packets, {moves} CPI transfers, P12/P13 and atomic rejections passed, IX +{far}, peak {peak} CU"

def main (args : List String) : IO Unit := do
  let [path, recordPath, tokenPath] := args
    | throw (IO.userError "expected: vault.so run.avt spl_token_2022-11.0.0.so")
  let elf ← IO.FS.readBinFile path
  let token ← IO.FS.readBinFile tokenPath
  unless Crypto.Sha256.hash token = tokenImageDigest do
    throw (IO.userError "wrong SPL Token-2022 program image")
  let capture ← IO.FS.readBinFile recordPath
  let some ((pid, packets),_) := readCapture {b := capture}
    | throw (IO.userError "invalid AVT2 capture")
  for (name,f) in features do
    checkLayout elf token pid packets name f
