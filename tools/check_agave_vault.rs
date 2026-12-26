---
[package]
edition = "2024"

[dependencies]
litesvm = "=0.18.3"
solana-account = "=4.7.0"
solana-address = { version = "=2.8.0", features = ["curve25519"] }
solana-instruction = "=3.5.1"
solana-instruction-error = "=2.5.0"
solana-keypair = "=3.1.2"
solana-message = "=4.6.0"
solana-sbpf = "=0.23.0"
solana-signer = "=3.0.1"
solana-transaction = "=4.3.0"
solana-transaction-error = "=3.4.0"
solana-system-interface = { version = "=3.3.0", features = ["bincode"] }
spl-token-2022-interface = "=4.0.0"
solana-keccak-hasher = { version = "=3.1.0", features = ["sha3"] }
solana-compute-budget-interface = "=3.1.0"
tempfile = "=3.27.0"

[profile.dev]
debug = 0
---
// SPDX-License-Identifier: AGPL-3.0-only
//! Run with cargo +nightly -Zscript tools/check_agave_vault.rs <vault.so> [replay.avt] [replay384.avt]
//! AURORA_PROOF_CMD names the proof generator plus any fixed arguments.
//! Its default is lake env lean --run tools/GenerateVaultProof.lean.
//! AURORA_WHIR384_CMD defaults to lake env lean --run tools/GenerateWhir384.lean.
//! Build Aurora.Target.AgaveAprofFixture Aurora.Target.AgaveWhir384Source first.
//! The fee payer funds account creation via the System Program. Token-2022 initializes each SPL account.
//! Signed transactions exercise the ELF, CPI and independent recovery.
//! Optional replay.avt is the successful AVT2 trace for CheckAgaveVault.lean.

use litesvm::{LiteSVM, types::TransactionResult};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_sbpf::{
    elf::Executable,
    memory_region::MemoryMapping,
    program::{BuiltinProgram, SBPFVersion},
    verifier::RequisiteVerifier,
    vm::{Config, ContextObject},
};
use solana_signer::Signer;
use solana_system_interface::instruction::create_account;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use spl_token_2022_interface::{ID as TOKEN, instruction as spl};
use std::{ptr::NonNull, sync::Arc};

const STATE: usize = 2560;
// The second account layout requires two extra upload chunks for the
// WHIR384 public opening, proof and padding. Both use the same deployed ELF.
const EXTENDED: usize = 4096;
const PROOF: usize = 1812;
const CU_LIMIT: u32 = 1_400_000;
const BAD: InstructionError = InstructionError::InvalidAccountData;
const MISSING: InstructionError = InstructionError::MissingRequiredSignature;
const INVALID: InstructionError = InstructionError::Custom(1);
const DECIMALS: u8 = 6;
const FUNDING: u64 = 1_000_000;

// Only the verifier uses this type. Execution takes place under Agave's
// actual syscall registry and memory mapping in LiteSVM.
enum Static {}
impl ContextObject for Static {
    fn consume(&mut self, _: u64) {
        match *self {}
    }
    fn get_remaining(&self) -> u64 {
        match *self {}
    }
    fn active_mapping_ptr(&mut self) -> NonNull<MemoryMapping> {
        match *self {}
    }
}

fn load(elf: &[u8]) {
    let loader = Arc::new(BuiltinProgram::new_loader(Config {
        enabled_sbpf_versions: SBPFVersion::V3..=SBPFVersion::V3,
        reject_broken_elfs: true,
        ..Config::default()
    }));
    let program =
        Executable::<Static>::from_elf(elf, loader.clone()).expect("strict sBPFv3 loader");
    program
        .verify::<RequisiteVerifier>()
        .expect("instruction verifier");
    assert_eq!(&elf[16..20], &[3, 0, 0xf7, 0]); // ET_DYN, EM_BPF
    assert_eq!(program.get_entrypoint_instruction_offset(), 0);
    let headers = u16::from_le_bytes(elf[56..58].try_into().unwrap());
    let ro = program.get_ro_section();
    let start = if ro.is_empty() { 120 } else { 176 };
    assert_eq!(headers, if ro.is_empty() { 1 } else { 2 });
    assert_eq!(ro, &elf[start..start + ro.len()]);
    let (address, code) = program.get_text_bytes();
    assert_eq!(address, 1 << 32);
    assert!(!code.is_empty());
    assert_eq!(code, &elf[start + ro.len()..]);
    for at in [18, 24, 48, start - 48, start - 24] {
        // machine, entry, flags, offset, filesz
        let mut bad = elf.to_vec();
        bad[at] ^= 1;
        assert!(
            Executable::from_elf(&bad, loader.clone()).is_err(),
            "ELF byte {at}"
        );
    }
    println!(
        "{} bytes, {} sBPFv3 instructions, 5 malformed headers rejected",
        elf.len(),
        code.len() / 8
    );
}

fn send(
    vm: &mut LiteSVM,
    payer: &Keypair,
    keys: &[&Keypair],
    ixs: &[Instruction],
) -> TransactionResult {
    vm.expire_blockhash();
    let message = Message::new(ixs, Some(&payer.pubkey()));
    let mut signers = vec![payer];
    signers.extend_from_slice(keys);
    let tx = Transaction::new(&signers, message, vm.latest_blockhash());
    // One short-vec length byte for the handful of signatures in these packets.
    let size = 1 + 64 * tx.signatures.len() + tx.message_data().len();
    assert!(size <= 1232, "transaction is {size} bytes");
    vm.send_transaction(tx)
}

fn create(
    vm: &mut LiteSVM,
    payer: &Keypair,
    space: usize,
    owner: Address,
    init: impl FnOnce(&Address) -> Option<Instruction>,
) -> Keypair {
    let pair = Keypair::new();
    let address = pair.pubkey();
    let mut ops = vec![create_account(
        &payer.pubkey(),
        &address,
        vm.minimum_balance_for_rent_exemption(space),
        space as u64,
        &owner,
    )];
    ops.extend(init(&address));
    send(vm, payer, &[&pair], &ops).unwrap();
    pair
}

struct Vault {
    state_len: usize,
    vm: LiteSVM,
    payer: Keypair,
    state: Keypair,
    owner: Keypair,
    peer: Keypair,
    id: Address,
    pda: Address,
    bump: u8,
    source: Address,
    mint: Address,
    dest: Address,
    multisig: Address,
}

impl Vault {
    fn new(elf: &[u8], state_len: usize) -> Self {
        let mut vm = LiteSVM::new().with_sigverify(true);
        let id = Address::new_unique();
        vm.add_program(id, elf).expect("deploy");
        let payer = Keypair::new();
        let owner = Keypair::new();
        let peer = Keypair::new();
        vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
        vm.airdrop(&owner.pubkey(), 10_000_000).unwrap();
        vm.airdrop(&peer.pubkey(), 10_000_000).unwrap();

        let state = create(&mut vm, &payer, state_len, id, |_| None);
        let fresh = vm.get_account(&state.pubkey()).unwrap();
        assert_eq!(fresh.owner, id);
        assert_eq!(fresh.data, vec![0; state_len]);
        let (pda, bump) = Address::find_program_address(&[state.pubkey().as_ref()], &id);
        let mint = create(&mut vm, &payer, 82, TOKEN, |k| {
            Some(spl::initialize_mint2(&TOKEN, k, &payer.pubkey(), None, DECIMALS).unwrap())
        })
        .pubkey();
        let multisig = create(&mut vm, &payer, 355, TOKEN, |k| {
            Some(
                spl::initialize_multisig2(&TOKEN, k, &[&pda, &owner.pubkey(), &peer.pubkey()], 2)
                    .unwrap(),
            )
        })
        .pubkey();
        let source = create(&mut vm, &payer, 165, TOKEN, |k| {
            Some(spl::initialize_account3(&TOKEN, k, &mint, &multisig).unwrap())
        })
        .pubkey();
        let dest = create(&mut vm, &payer, 165, TOKEN, |k| {
            Some(spl::initialize_account3(&TOKEN, k, &mint, &peer.pubkey()).unwrap())
        })
        .pubkey();
        let mint_to = spl::mint_to(&TOKEN, &mint, &source, &payer.pubkey(), &[], FUNDING).unwrap();
        send(&mut vm, &payer, &[], &[mint_to]).unwrap();

        let sig = vm.get_account(&multisig).unwrap();
        assert_eq!(&sig.data[..3], &[2, 3, 1]);
        assert_eq!(&sig.data[3..35], pda.as_ref());
        assert_eq!(&sig.data[35..67], owner.pubkey().as_ref());
        assert_eq!(&sig.data[67..99], peer.pubkey().as_ref());
        Self {
            vm,
            payer,
            state_len,
            state,
            owner,
            peer,
            id,
            pda,
            bump,
            source,
            mint,
            dest,
            multisig,
        }
    }

    fn instruction(&self, init: bool, data: Vec<u8>) -> Instruction {
        Instruction {
            program_id: self.id,
            accounts: vec![
                AccountMeta::new(self.state.pubkey(), init),
                AccountMeta::new_readonly(self.owner.pubkey(), true),
                AccountMeta::new_readonly(self.pda, false),
                AccountMeta::new(self.source, false),
                AccountMeta::new_readonly(self.mint, false),
                AccountMeta::new(self.dest, false),
                AccountMeta::new_readonly(self.multisig, false),
                AccountMeta::new_readonly(TOKEN, false),
            ],
            data,
        }
    }

    fn snapshot(&self, ix: &Instruction) -> Vec<Account> {
        ix.accounts
            .iter()
            .map(|m| self.vm.get_account(&m.pubkey).unwrap_or_default())
            .collect()
    }
}

fn words(xs: &[u64]) -> Vec<u8> {
    xs.iter().copied().flat_map(u64::to_le_bytes).collect()
}

fn encode_account(out: &mut Vec<u8>, acc: &Account) {
    out.extend(acc.lamports.to_le_bytes());
    out.extend(acc.owner.as_ref());
    out.push(u8::from(acc.executable));
    out.extend((acc.data.len() as u64).to_le_bytes());
    out.extend(&acc.data);
}

fn encode_packet(ix: &Instruction, before: &[Account], after: &[Account]) -> Vec<u8> {
    let mut out = words(&[ix.data.len() as u64]);
    out.extend(&ix.data);
    out.extend((ix.accounts.len() as u64).to_le_bytes());
    for ((meta, pre), post) in ix.accounts.iter().zip(before).zip(after) {
        out.extend(meta.pubkey.as_ref());
        out.push(u8::from(meta.is_writable));
        out.push(u8::from(meta.is_signer));
        encode_account(&mut out, pre);
        encode_account(&mut out, post);
    }
    out
}

fn replay(id: &Address, packets: &[Vec<u8>]) -> Vec<u8> {
    let mut out = b"AVT2".to_vec();
    out.extend(id.as_ref());
    out.extend((packets.len() as u64).to_le_bytes());
    for packet in packets {
        out.extend(packet);
    }
    out
}

fn read(data: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(data[off..off + 8].try_into().unwrap())
}

fn write(data: &mut [u8], off: usize, value: u64) {
    data[off..off + 8].copy_from_slice(&value.to_le_bytes())
}

// Independent implementation of defaultCompress256 and commitBonsaiVault.
// Tag 1 is part of the message, before Keccak's own padding.
fn h(a: &[u8], b: &[u8]) -> [u8; 32] {
    assert_eq!((a.len(), b.len()), (32, 32));
    solana_keccak_hasher::hashv(&[a, b, &[1]]).to_bytes()
}

fn root(state: &[u8]) -> [u8; 32] {
    let domain = words(&[0x424f4e534149, 1, 0, 0]);
    let keys = h(
        &h(&domain, &state[48..80]),
        &h(&state[80..112], &state[112..144]),
    );
    let counters = h(&state[16..48], &state[208..240]);
    h(&h(&keys, &counters), &h(&state[144..176], &state[176..208]))
}

struct Receipt {
    args: Vec<u8>,
    claim: Vec<u8>,
    chunks: Vec<Vec<u8>>,
    mutations: Vec<(&'static str, Vec<Vec<u8>>)>,
}

fn generator(env: &str, default: &str) -> std::process::Command {
    let command = std::env::var(env).unwrap_or_else(|_| default.into());
    let mut cmd = command.split_whitespace();
    let mut result = std::process::Command::new(cmd.next().expect("proof generator executable"));
    result.args(cmd);
    result
}

impl Receipt {
    fn new(old: &[u8], amount: u64, next: &[u64; 4], extended: bool) -> Self {
        let mut args = words(&[amount, DECIMALS.into()]);
        args.extend(old);
        let dir = tempfile::tempdir().unwrap();
        let mut whir = vec![];
        if extended {
            let file = dir.path().join("whir.bin");
            let status = generator(
                "AURORA_WHIR384_CMD",
                "lake env lean --run tools/GenerateWhir384.lean",
            )
            .arg(&file)
            .arg(next[0].to_string())
            .status()
            .expect("execute WHIR generator");
            assert!(status.success(), "WHIR generator exited {status}");
            whir = std::fs::read(file).unwrap();
            assert_eq!(whir.len(), 1096);
            args.extend(solana_keccak_hasher::hash(&whir[..120]).to_bytes());
            whir.resize(1536, 0);
        } else {
            args.extend(words(next));
        }
        assert_eq!(args.len(), 80);
        let file = dir.path().join("proof.aprf");
        let status = generator(
            "AURORA_PROOF_CMD",
            "lake env lean --run tools/GenerateVaultProof.lean",
        )
        .args((0..10).map(|i| read(&args, 8 * i).to_string()))
        .arg(&file)
        .arg("--mutations")
        .status()
        .expect("execute proof generator");
        assert!(status.success(), "proof generator exited {status}");
        let packet = std::fs::read(&file).unwrap();
        assert_eq!(packet.len(), 24 + PROOF);
        let (claim, proof) = packet.split_at(24);
        let mutations = [
            ("seal", "SealC"),
            ("path", "Merkle path"),
            ("fold", "WHIR fold"),
            ("claim", "wire claim"),
        ]
        .map(|(suffix, what)| {
            let altered = std::fs::read(dir.path().join(format!("proof.aprf.{suffix}"))).unwrap();
            assert_eq!(altered.len(), packet.len());
            let (same, other) = altered.split_at(24);
            assert_eq!(same, claim);
            assert_ne!(&other[..PROOF - 32], &proof[..PROOF - 32]);
            assert_ne!(&other[PROOF - 32..], &proof[PROOF - 32..]);
            (what, Self::upload_chunks(other.to_vec()))
        });
        let mut all = proof.to_vec();
        all.resize(2048, 0);
        all.extend(whir);
        Self {
            args,
            claim: claim.to_vec(),
            chunks: Self::upload_chunks(all),
            mutations: mutations.into(),
        }
    }

    fn upload_chunks(mut proof: Vec<u8>) -> Vec<Vec<u8>> {
        proof.resize(proof.len().next_multiple_of(512), 0);
        proof
            .chunks_exact(512)
            .enumerate()
            .map(|(i, b)| {
                let mut data = words(&[2, i as u64]);
                data.extend(b);
                data
            })
            .collect()
    }

    fn settle(&self) -> Vec<u8> {
        [words(&[1]), self.args.clone(), self.claim.clone()].concat()
    }

    fn repin(&self) -> Vec<u8> {
        [words(&[3]), self.claim.clone()].concat()
    }
}

impl Vault {
    fn initial(&self) -> Vec<u8> {
        let mut data = vec![0u8; self.state_len];
        write(&mut data, 0, 1);
        write(&mut data, 8, self.bump.into());
        write(&mut data, 16, 123);
        for (index, k) in [self.pda, self.owner.pubkey(), self.peer.pubkey()]
            .iter()
            .enumerate()
        {
            data[(48 + 32 * index)..(80 + 32 * index)].copy_from_slice(k.as_ref());
        }
        data[144..240].copy_from_slice(&words(&[
            0x0123456789abcdef,
            17,
            u64::MAX,
            19,
            20,
            21,
            22,
            23,
            24,
            25,
            26,
            27,
        ]));
        let hash = root(&data);
        data[240..272].copy_from_slice(&hash);
        for (index, k) in [self.source, self.mint, self.dest, self.multisig]
            .iter()
            .enumerate()
        {
            data[(272 + 32 * index)..(304 + 32 * index)].copy_from_slice(k.as_ref());
        }
        data
    }

    fn invoke(&mut self, ix: &Instruction) -> TransactionResult {
        let signers: Vec<_> = [&self.owner, &self.state, &self.peer]
            .into_iter()
            .filter(|k| {
                ix.accounts
                    .iter()
                    .any(|m| m.pubkey == k.pubkey() && m.is_signer)
            })
            .collect();
        let ops = [
            ComputeBudgetInstruction::set_compute_unit_limit(CU_LIMIT),
            ix.clone(),
        ];
        send(&mut self.vm, &self.payer, &signers, &ops)
    }

    fn raw_token(&mut self, owner: bool, peer: bool, amount: u64) -> TransactionResult {
        let keys: Vec<_> = owner
            .then_some(&self.owner)
            .into_iter()
            .chain(peer.then_some(&self.peer))
            .collect();
        let signers: Vec<_> = keys.iter().map(|k| k.pubkey()).collect();
        let transfer = spl::transfer_checked(
            &TOKEN,
            &self.source,
            &self.mint,
            &self.dest,
            &self.multisig,
            &signers.iter().collect::<Vec<_>>(),
            amount,
            DECIMALS,
        )
        .unwrap();
        send(&mut self.vm, &self.payer, &keys, &[transfer])
    }

    fn balances(&self) -> (u64, u64) {
        let balance = |address| read(&self.vm.get_account(&address).unwrap().data, 64);
        (balance(self.source), balance(self.dest))
    }
}

struct Trial {
    vault: Vault,
    packets: Vec<Vec<u8>>,
    rejected: usize,
    max_cu: u64,
}

impl Trial {
    fn accept(&mut self, data: Vec<u8>) {
        let tag = read(&data, 0);
        let v = &mut self.vault;
        let ix = v.instruction(tag == 0 || tag == 3, data);
        let before = v.snapshot(&ix);
        let mut expected = before.clone();
        let state = &mut expected[0].data;
        match tag {
            0 => {
                assert_eq!(state, &vec![0; v.state_len]);
                *state = v.initial();
                state[400..424].copy_from_slice(&ix.data[120..144]);
            }
            1 => {
                for offset in [24, 40] {
                    let new = read(state, offset).checked_add(1).unwrap();
                    write(state, offset, new);
                }
                state[176..208].copy_from_slice(&ix.data[56..88]);
                let hash = root(state);
                state[240..272].copy_from_slice(&hash);
                write(state, 424, 0);
                let amount = read(&ix.data, 8);
                write(
                    &mut expected[3].data,
                    64,
                    read(&before[3].data, 64).checked_sub(amount).unwrap(),
                );
                write(
                    &mut expected[5].data,
                    64,
                    read(&before[5].data, 64).checked_add(amount).unwrap(),
                );
            }
            2 => {
                let index = read(&ix.data, 8) as usize;
                let offset = 512 + index * 512;
                state[offset..offset + 512].copy_from_slice(&ix.data[16..]);
                let mask = read(state, 424) | 1 << index;
                write(state, 424, mask);
            }
            3 => {
                state[400..424].copy_from_slice(&ix.data[8..]);
                write(state, 424, 0);
            }
            _ => unreachable!(),
        }
        let meta = v
            .invoke(&ix)
            .unwrap_or_else(|err| panic!("tag {tag}: {err:?}"));
        self.max_cu = self.max_cu.max(meta.compute_units_consumed);
        let after = v.snapshot(&ix);
        for (index, (want, got)) in expected.iter().zip(&after).enumerate() {
            if want != got {
                let at = want.data.iter().zip(&got.data).position(|(x, y)| x != y);
                panic!("tag {tag}, account {index} mismatched, first differing byte {at:?}");
            }
        }
        if tag == 1 {
            let cpis: Vec<_> = meta.inner_instructions.iter().flatten().collect();
            assert_eq!(cpis.len(), 1, "expected exactly one CPI: {meta:?}");
            assert_eq!(cpis[0].stack_height, 2);
            let budget = ComputeBudgetInstruction::set_compute_unit_limit(CU_LIMIT);
            let message = Message::new(&[budget, ix.clone()], Some(&v.payer.pubkey()));
            let inner = &cpis[0].instruction;
            assert_eq!(message.account_keys[inner.program_id_index as usize], TOKEN);
            let accounts: Vec<_> = inner
                .accounts
                .iter()
                .map(|i| message.account_keys[*i as usize])
                .collect();
            assert_eq!(
                accounts,
                [
                    v.source,
                    v.mint,
                    v.dest,
                    v.multisig,
                    v.pda,
                    v.owner.pubkey()
                ]
            );
            let mut data = vec![12];
            data.extend(&ix.data[8..16]);
            data.push(DECIMALS);
            assert_eq!(inner.data, data);
            println!(
                "TransferChecked {} units, {:?} balances, {} CU",
                read(&ix.data, 8),
                v.balances(),
                meta.compute_units_consumed
            );
        } else {
            assert_eq!(meta.inner_instructions.iter().flatten().count(), 0);
        }
        self.packets.push(encode_packet(&ix, &before, &after));
    }

    fn reject(&mut self, label: &str, ix: Instruction, error: InstructionError) {
        self.reject_at(label, ix, error, false);
    }

    fn reject_at(
        &mut self,
        label: &str,
        ix: Instruction,
        error: InstructionError,
        expect_cpi: bool,
    ) {
        let v = &mut self.vault;
        let all = v.instruction(false, vec![]);
        let before = v.snapshot(&all);
        let supplied = v.snapshot(&ix);
        let failure = v.invoke(&ix).expect_err(label);
        assert_eq!(
            failure.err,
            TransactionError::InstructionError(1, error),
            "{label}: {:?}",
            failure.meta.logs
        );
        let cpis: Vec<_> = failure.meta.inner_instructions.iter().flatten().collect();
        assert_eq!(cpis.len(), usize::from(expect_cpi), "{label}: CPI count");
        if expect_cpi {
            assert_eq!(cpis[0].instruction.data[0], 12, "{label}: TransferChecked");
            assert!(
                failure
                    .meta
                    .logs
                    .iter()
                    .any(|l| l.contains(&format!("Program {TOKEN} failed"))),
                "{label}: Token-2022 did not reject"
            );
        }
        self.max_cu = self.max_cu.max(failure.meta.compute_units_consumed);
        assert_eq!(
            v.snapshot(&all),
            before,
            "{label}: canonical account mutation"
        );
        assert_eq!(
            v.snapshot(&ix),
            supplied,
            "{label}: supplied account mutation"
        );
        self.rejected += 1;
    }
}

fn mutate(data: &[u8], offset: usize) -> Vec<u8> {
    let mut bad = data.to_vec();
    bad[offset] ^= 1;
    bad
}

impl Trial {
    fn new(elf: &[u8], state_len: usize) -> Self {
        Self {
            vault: Vault::new(elf, state_len),
            packets: vec![],
            rejected: 0,
            max_cu: 0,
        }
    }

    fn reject_data(&mut self, label: &str, data: Vec<u8>, error: InstructionError) {
        self.reject(label, self.vault.instruction(false, data), error);
    }

    fn check_outsider(&mut self, data: &[u8], init: bool) {
        let mut ix = self.vault.instruction(init, data.to_vec());
        ix.accounts[1].is_signer = false;
        self.reject("missing owner", ix.clone(), MISSING);
        ix.accounts[1] = AccountMeta::new_readonly(self.vault.peer.pubkey(), true);
        self.reject("wrong owner", ix, BAD);
    }

    fn initialize(&mut self, state: &[u8], receipt: &Receipt) {
        let mut data = words(&[0, self.vault.bump.into(), read(state, 16)]);
        data.extend(&state[144..240]);
        data.extend(&receipt.claim);
        let init = self.vault.instruction(true, data.clone());
        self.reject_data("state takeover", data.clone(), MISSING);
        self.check_outsider(&data, true);
        let mut wrong = init.clone();
        wrong.data[9] = 1;
        self.reject("truncated PDA bump", wrong, BAD);
        let mut wrong = init.clone();
        wrong.data[8] ^= 1;
        self.reject("wrong PDA bump", wrong, BAD);
        let mut wrong = init.clone();
        wrong.accounts[0].is_writable = false;
        self.reject("read-only state", wrong, BAD);
        let mut wrong = init.clone();
        wrong.accounts[2] = AccountMeta::new_readonly(self.vault.peer.pubkey(), false);
        self.reject("wrong PDA", wrong, BAD);
        let mut wrong = init.clone();
        wrong.accounts[5] = wrong.accounts[3].clone();
        self.reject("duplicate account", wrong, BAD);
        let mut wrong = init.clone();
        wrong.accounts.pop();
        self.reject("short account list", wrong, BAD);
        let mut wrong = init.clone();
        wrong
            .accounts
            .push(AccountMeta::new_readonly(self.vault.peer.pubkey(), false));
        self.reject("extra account", wrong, BAD);
        let mut wrong = init.clone();
        wrong.accounts[7] = AccountMeta::new_readonly(Address::default(), false);
        self.reject("wrong token program", wrong, BAD);
        // Real SPL state with the wrong quorum and real system-owned bytes
        // of the right length both fail, without constructing fake accounts.
        let v = &mut self.vault;
        let weak = create(&mut v.vm, &v.payer, 355, TOKEN, |k| {
            Some(
                spl::initialize_multisig2(
                    &TOKEN,
                    k,
                    &[&v.pda, &v.owner.pubkey(), &v.peer.pubkey()],
                    1,
                )
                .unwrap(),
            )
        })
        .pubkey();
        let source = create(&mut v.vm, &v.payer, 165, TOKEN, |k| {
            Some(spl::initialize_account3(&TOKEN, k, &v.mint, &weak).unwrap())
        })
        .pubkey();
        let mut wrong = init.clone();
        wrong.accounts[6].pubkey = weak;
        wrong.accounts[3].pubkey = source;
        self.reject("1-of-3 multisig", wrong, BAD);
        for (size, owner) in [
            (state.len() - 1, self.vault.id),
            (state.len() + 1, self.vault.id),
            (state.len(), Address::default()),
        ] {
            let v = &mut self.vault;
            let key = create(&mut v.vm, &v.payer, size, owner, |_| None);
            let mut wrong = init.clone();
            wrong.accounts[0].pubkey = key.pubkey();
            let before = v.snapshot(&wrong);
            let ops = [
                ComputeBudgetInstruction::set_compute_unit_limit(CU_LIMIT),
                wrong.clone(),
            ];
            let failure =
                send(&mut v.vm, &v.payer, &[&key, &v.owner], &ops).expect_err("wrong state");
            assert_eq!(failure.err, TransactionError::InstructionError(1, BAD));
            assert_eq!(v.snapshot(&wrong), before);
            self.rejected += 1;
        }
        self.accept(data);
        self.reject("double initialization", init, BAD);
    }

    fn stage(&mut self, receipt: &Receipt) {
        self.check_outsider(&receipt.chunks[0], false);
        let mut bad = receipt.chunks[0].clone();
        write(&mut bad, 8, receipt.chunks.len() as u64);
        self.reject_data("invalid slot", bad.clone(), BAD);
        write(&mut bad, 8, 1u64 << 48);
        self.reject_data("truncated slot", bad, BAD);
        for i in [2, 1, 0] {
            self.accept(receipt.chunks[i].clone());
        }
        for chunk in &receipt.chunks[3..] {
            self.reject_data("incomplete upload", receipt.settle(), BAD);
            self.accept(chunk.clone());
        }
    }

    // Alter the staged proof by ordinary signed transactions, then reject
    // the signed settlement and restore through further ordinary uploads.
    // The net effect on all eight accounts is zero, so exclude this detour
    // from the replay stream of contiguous successful settlements.
    fn reject_staged(&mut self, receipt: &Receipt, label: &str, changes: &[Vec<u8>]) {
        let ix = self.vault.instruction(false, receipt.settle());
        let before = self.vault.snapshot(&ix);
        let start = self.packets.len();
        for chunk in changes {
            self.accept(chunk.clone());
        }
        self.reject(label, ix.clone(), INVALID);
        for chunk in changes {
            let index = read(chunk, 8) as usize;
            self.accept(receipt.chunks[index].clone());
        }
        assert_eq!(self.vault.snapshot(&ix), before);
        self.packets.truncate(start);
    }

    fn reject_forgery(&mut self, receipt: &Receipt) {
        for (what, chunks) in &receipt.mutations {
            self.reject_staged(receipt, what, chunks);
        }
        for offset in [0, 7, 64, 511, 512, 1000, 1024, 1536, 1811, 1812, 2047] {
            let original = &receipt.chunks[offset / 512];
            let bad = mutate(original, 16 + offset % 512);
            self.reject_staged(receipt, "altered proof", &[bad]);
        }
        if receipt.chunks.len() == 7 {
            for offset in [0, 119, 120, 169, 367, 511, 512, 663, 1024, 1095, 1096, 1535] {
                let original = &receipt.chunks[4 + offset / 512];
                let bad = mutate(original, 16 + offset % 512);
                self.reject_staged(receipt, "WHIR384 pins, opening or padding", &[bad]);
            }
        }
        let data = receipt.settle();
        self.check_outsider(&data, false);
        let mut zero = data.clone();
        write(&mut zero, 8, 0);
        self.reject_data("zero amount", zero, BAD);
        for offset in [16, 17, 24, 32, 40, 48, 88, 96, 104] {
            self.reject_data("decimals, root or claim", mutate(&data, offset), BAD);
        }
        for offset in [8, 15, 56, 64, 72, 80] {
            self.reject_data(
                "unbound transfer or portfolio",
                mutate(&data, offset),
                INVALID,
            );
        }
        for tag in [4, u64::MAX, (1u64 << 32) + 1] {
            let mut bad = data.clone();
            write(&mut bad, 0, tag);
            self.reject_data("unknown tag", bad, BAD);
        }
        for len in [0, 7, 111, 113] {
            let mut bad = data.clone();
            bad.resize(len, 0);
            self.reject_data("wrong instruction length", bad, BAD);
        }
        for index in [0, 3, 5] {
            let mut ix = self.vault.instruction(false, data.clone());
            ix.accounts[index].is_writable = false;
            self.reject("read-only", ix, BAD);
        }
        let v = &mut self.vault;
        let alternate = create(&mut v.vm, &v.payer, 165, TOKEN, |k| {
            Some(spl::initialize_account3(&TOKEN, k, &v.mint, &v.peer.pubkey()).unwrap())
        })
        .pubkey();
        let mut bad = self.vault.instruction(false, data);
        bad.accounts[5].pubkey = alternate;
        self.reject("destination substitution", bad, BAD);
    }

    fn recovery(&mut self) {
        let v = &mut self.vault;
        let before = v.vm.get_account(&v.state.pubkey());
        let (balance, paid) = v.balances();
        for owner in [true, false] {
            let failure = v.raw_token(owner, !owner, balance).expect_err("1 of 3");
            assert_eq!(failure.err, TransactionError::InstructionError(0, MISSING));
            assert_eq!(v.balances(), (balance, paid));
        }
        // No Aurora instruction, state account, or PDA appears in this message.
        v.raw_token(true, true, balance).unwrap();
        assert_eq!(v.balances(), (0, FUNDING));
        assert_eq!(v.vm.get_account(&v.state.pubkey()), before);
        println!(
            "Raw Token-2022 rejected each single signer; owner + peer recovered {balance} units"
        );
    }
}

fn run(elf: &[u8], extended: bool, trace: Option<std::ffi::OsString>) {
    let size = if extended { EXTENDED } else { STATE };
    println!("{size}-byte vault");
    let mut t = Trial::new(elf, size);
    let initial = t.vault.initial();
    let first = Receipt::new(&initial[240..272], 7, &[91, 92, 93, 94], extended);
    t.reject_data("upload before initialization", first.chunks[0].clone(), BAD);
    t.reject_data("settle before initialization", first.settle(), BAD);
    t.initialize(&initial, &first);
    t.stage(&first);
    t.reject_forgery(&first);
    t.accept(first.settle());
    t.reject_data("replayed settlement", first.settle(), BAD);
    let state = t.vault.vm.get_account(&t.vault.state.pubkey()).unwrap();
    let second = Receipt::new(&state.data[240..272], 11, &[101, 102, 103, 104], extended);
    t.reject_data("unsigned claim update", second.repin(), MISSING);
    t.check_outsider(&second.repin(), true);
    t.accept(second.repin());
    t.stage(&second);
    t.accept(second.settle());
    assert_eq!(t.vault.balances(), (FUNDING - 18, 18));
    assert_eq!(t.packets.len(), 4 + 2 * first.chunks.len());
    if let Some(path) = trace {
        std::fs::write(path, replay(&t.vault.id, &t.packets)).unwrap();
    }
    // The third statement is valid, but the token account lacks funds.
    // A CPI rejection must revert the entire transaction.
    let state = t.vault.vm.get_account(&t.vault.state.pubkey()).unwrap();
    let huge = Receipt::new(
        &state.data[240..272],
        FUNDING + 1,
        &[111, 112, 113, 114],
        extended,
    );
    t.accept(huge.repin());
    t.stage(&huge);
    t.reject_at(
        "insufficient tokens",
        t.vault.instruction(false, huge.settle()),
        InstructionError::Custom(1),
        true,
    );
    t.recovery();
    println!("Recomputed-checksum SealC, path, fold and claim mutations rejected before CPI");
    println!(
        "Fresh initialization, 2 rotations, {} atomic rejections; max {} CU",
        t.rejected, t.max_cu
    );
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    assert!(
        (1..=3).contains(&args.len()),
        "expected vault ELF and optional replay paths"
    );
    let elf = std::fs::read(args.next().expect("vault .so")).unwrap();
    load(&elf);
    run(&elf, false, args.next());
    run(&elf, true, args.next());
}
