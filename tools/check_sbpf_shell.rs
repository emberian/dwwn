---
[package]
edition = "2024"

[dependencies]
blake3 = "=1.8.9"
keccak = "=0.1.6"
agave-feature-set = "=4.3.2"
litesvm = "=0.18.3"
solana-address = "=2.8.0"
solana-instruction = "=3.5.1"
solana-instruction-error = "=2.5.0"
solana-keccak-hasher = { version = "=3.1.0", features = ["sha3"] }
solana-keypair = "=3.1.2"
solana-message = "=4.6.0"
solana-signer = "=3.0.1"
solana-transaction = "=4.3.0"
solana-transaction-error = "=3.4.0"

[profile.dev]
debug = 0
---
// SPDX-License-Identifier: AGPL-3.0-only
//! cargo +nightly -Zscript tools/check_sbpf_shell.rs build/chain
//!
//! For the double-squeeze test, run the following two commands.
//! lake env lean --run tools/EmitSbpfProfiles.lean build/chain/profiles
//! cargo +nightly -Zscript tools/check_sbpf_shell.rs build/chain --profiles build/chain/profiles
//!
//! One ELF handles multiple roots, paths, challenges and arithmetic witnesses.
//! Every program invocation
//! uses a signed transaction with Agave's own accounts and hash syscalls.
//! The same negative corpus runs on the 384-bit multiproof executable.

use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keccak_hasher::hashv;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;
use std::{
    fs,
    path::{Path, PathBuf},
};

fn words(xs: &[u64]) -> Vec<u8> {
    xs.iter().copied().flat_map(u64::to_le_bytes).collect()
}

fn compress(left: &[u8], right: &[u8]) -> [u8; 32] {
    hashv(&[left, right, &[1]]).to_bytes()
}

fn squeeze(profile: &str, transcript: &[u8], cursor: u64) -> [u8; 32] {
    // AURFS001, then self-delimiting cursor and transcript word count.
    assert!(!transcript.is_empty() && transcript.len() % 8 == 0);
    let mut frame = b"AURFS001".to_vec();
    frame.extend(words(&[u64::from(cursor != 0)]));
    if cursor != 0 {
        frame.extend(words(&[cursor]));
    }
    frame.extend(words(&[1, transcript.len() as u64 / 8]));
    frame.extend(transcript);
    match profile {
        "keccak" => hashv(&[&frame]).to_bytes(),
        "blake3" => *blake3::hash(&frame).as_bytes(),
        "core" => {
            // The core profile has a 16-word rate with SHA-3 padding.
            let mut lanes = [0u64; 25];
            for (i, chunk) in frame.chunks_exact(8).enumerate() {
                lanes[i % 16] ^= u64::from_le_bytes(chunk.try_into().unwrap());
                if i % 16 == 15 {
                    keccak::f1600(&mut lanes);
                }
            }
            lanes[frame.len() / 8 % 16] ^= 6;
            lanes[15] ^= 1 << 63;
            keccak::f1600(&mut lanes);
            words(&lanes[..4]).try_into().unwrap()
        }
        _ => unreachable!(),
    }
}

fn packet(root: &[u8; 32], challenge: &[u8; 32], proof: &[u8]) -> Vec<u8> {
    let mut data = words(&[8, 8]);
    data.extend(root);
    data.extend(challenge);
    data.extend(proof);
    data
}

fn opening(leaf: &[u8], sibling: &[u8]) -> Vec<u8> {
    let claim = squeeze("keccak", &[leaf, &words(&[19])].concat(), 0);
    packet(&compress(leaf, sibling), &claim, &[leaf, sibling].concat())
}

struct Shell {
    vm: LiteSVM,
    id: Address,
    payer: Keypair,
}

impl Shell {
    fn deploy(dir: &Path, name: &str, mut vm: LiteSVM) -> Self {
        let elf = fs::read(dir.join(format!("{name}.so"))).expect("verifier ELF");
        assert_eq!(&elf[48..52], &3u32.to_le_bytes(), "sBPFv3");
        let id = Address::new_unique();
        // This goes through Agave's ProgramCacheEntry::load and RequisiteVerifier.
        vm.add_program(id, &elf).expect("load and verify");
        let payer = Keypair::new();
        vm.airdrop(&payer.pubkey(), 1_000_000_000).unwrap();
        Self { vm, id, payer }
    }

    fn transaction(&mut self, data: &[u8], accounts: Vec<AccountMeta>) -> Transaction {
        self.vm.expire_blockhash();
        let ix = Instruction {
            program_id: self.id,
            accounts,
            data: data.to_vec(),
        };
        let msg = Message::new(&[ix], Some(&self.payer.pubkey()));
        Transaction::new(&[&self.payer], msg, self.vm.latest_blockhash())
    }

    fn accept(&mut self, data: &[u8]) -> u64 {
        let tx = self.transaction(data, vec![]);
        self.vm
            .send_transaction(tx)
            .expect("valid opening")
            .compute_units_consumed
    }

    fn reject(
        &mut self,
        label: &str,
        data: &[u8],
        accounts: Vec<AccountMeta>,
        error: InstructionError,
    ) -> u64 {
        let tx = self.transaction(data, accounts);
        let failed = self.vm.send_transaction(tx).expect_err(label);
        assert_eq!(
            failed.err,
            TransactionError::InstructionError(0, error),
            "{label}: {:?}",
            failed.meta.logs
        );
        failed.meta.compute_units_consumed
    }

    fn refuse(&mut self, label: &str, data: &[u8]) -> u64 {
        self.reject(label, data, vec![], InstructionError::Custom(1))
    }

    fn negative_corpus(&mut self, packet: &[u8], extra_account_error: InstructionError) {
        // Keep malformed transactions separate from program-level refusals.
        let mut unsigned = self.transaction(packet, vec![]);
        unsigned.signatures[0] = Default::default();
        assert_eq!(
            self.vm.send_transaction(unsigned).unwrap_err().err,
            TransactionError::SignatureFailure
        );
        self.reject(
            "unexpected account",
            packet,
            vec![AccountMeta::new_readonly(self.payer.pubkey(), true)],
            extra_account_error,
        );

        for bit in 0..8 * packet.len() {
            let mut changed = packet.to_vec();
            changed[bit / 8] ^= 1 << (bit % 8);
            self.refuse(&format!("bit {bit}"), &changed);
        }
        for len in 0..packet.len() {
            self.refuse(&format!("length {len}"), &packet[..len]);
        }
        for extra in [1, 8, 32] {
            let mut long = packet.to_vec();
            long.resize(packet.len() + extra, 0);
            self.refuse("trailing bytes", &long);
        }
        println!(
            "{} bit flips, {} wrong lengths, extra account and unsigned transaction checked",
            packet.len() * 8,
            packet.len() + 3
        );
    }
}

// The Agave blake3 syscall is feature gated. Enable the real builtin before
// creating the runtime environments, only for these BLAKE3 fixtures.
fn profile_vm(name: &str) -> LiteSVM {
    if name != "blake3" {
        return LiteSVM::new();
    }
    let mut features = LiteSVM::mainnet_feature_set();
    features.activate(&agave_feature_set::blake3_syscall_enabled::id(), 0);
    LiteSVM::default()
        .with_feature_set(features)
        .with_builtins()
        .with_lamports(1_000_000_000_000)
        .with_sysvars()
        .with_feature_accounts()
        .with_default_programs()
        .with_sigverify(true)
        .with_blockhash_check(true)
}

// Use one binary per hash profile. Changing every proof word between runs
// keeps the expected challenges completely external to code generation.
fn profiles(dir: &Path) {
    for name in ["keccak", "core", "blake3"] {
        let mut shell = Shell::deploy(dir, name, profile_vm(name));
        for seed in [0, u64::MAX] {
            // Eleven words and one tag plus the four-word frame fill a whole
            // core sponge block. Padding must trigger another permutation.
            let proof = words(&(0..11).map(|i| seed ^ i).collect::<Vec<_>>());
            let opening = |tag| {
                let mut transcript = proof.clone();
                transcript.extend(words(&[tag]));
                let first = squeeze(name, &transcript, 0);
                transcript.extend(first);
                transcript.extend(words(&[33]));
                let second = squeeze(name, &transcript, 1);
                [words(&[4, 11]), second.to_vec(), proof.clone()].concat()
            };
            let valid = opening(19);
            let cu = shell.accept(&valid);
            shell.refuse("incorrect first tag", &opening(18));
            for limb in 0..4 {
                let mut bad = valid.clone();
                bad[16 + 8 * limb + 7] ^= 128;
                shell.refuse("incorrect challenge limb", &bad);
            }
            let mut stale = valid;
            *stale.last_mut().unwrap() ^= 128;
            shell.refuse("changed proof with old challenge", &stale);
            println!(
                "LiteSVM: {name} squeeze on seed {seed:#x} ({cu} CU), stale proof, wrong tag and all four limb mutations rejected"
            );
        }
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let dir = PathBuf::from(args.next().expect("artifact directory"));
    if let Some(flag) = args.next() {
        assert_eq!(flag, "--profiles");
        profiles(Path::new(&args.next().expect("profile directory")));
        assert!(args.next().is_none(), "unexpected extra argument");
    }
    let mut shell = Shell::deploy(&dir, "aurora_bound_verifier", LiteSVM::new());
    let packet = fs::read(dir.join("aurora_bound_verifier.ix")).expect("bound verifier packet");

    // Each opening has its own public root and full transcript challenge.
    // A and B satisfy both equations. C has a one-bit product error.
    // D has the correct product and wrong affine sum.
    let a = words(&[7, 11, 77, 76]);
    let b = words(&[1, 2, 2, 13]);
    let c = words(&[7, 11, 76, 76]);
    let d = words(&[7, 11, 77, 77]);
    let sibling = words(&[0x55, 0x66, 0x77, 0x88]);
    assert_eq!(packet, opening(&a, &sibling), "wire layout");
    let first = shell.accept(&packet);
    let second = shell.accept(&opening(&b, &words(&[u64::MAX, 1, 2, 3])));
    // Swap in a different, valid statement and challenge but keep the old root.
    let mut stale = opening(&b, &sibling);
    stale[16..48].copy_from_slice(&packet[16..48]);
    shell.refuse("old root, different valid statement", &stale);
    let mut repartitioned = packet.clone();
    repartitioned[..16].copy_from_slice(&words(&[7, 9]));
    shell.refuse("same bytes, wrong public/proof split", &repartitioned);
    // The false equation must get farther than its own corrupted path.
    // This distinguishes a real arithmetic rejection from an implementation
    // that rejects all new openings at the root comparison.
    for (label, mut bad) in [
        ("authenticated bad product", opening(&c, &sibling)),
        ("authenticated bad affine", opening(&d, &sibling)),
    ] {
        let equation_cost = shell.refuse(label, &bad);
        *bad.last_mut().unwrap() ^= 1;
        let path_cost = shell.refuse("corrupted sibling", &bad);
        assert!(
            equation_cost > path_cost,
            "{label}: {equation_cost} <= {path_cost} CU"
        );
    }

    println!(
        "LiteSVM: two valid openings ({first}/{second} CU), authenticated false arithmetic rejected"
    );
    shell.negative_corpus(&packet, InstructionError::Custom(1));

    let mut merkle = Shell::deploy(&dir, "aurora_merkle384", LiteSVM::new());
    let proof = fs::read(dir.join("aurora_merkle384.ix")).expect("384-bit multiproof packet");
    // Queries 0, 1 and 3 use leaf 2 as the sole auxiliary digest.
    let expected = [
        words(&[1, 2, 3, 4, 5, 6]),
        words(&[7, 8, 9, 10, 11, 12]),
        words(&[19, 20, 21, 22, 23, u64::MAX]),
        words(&[13, 14, 15, 16, 17, 18]),
    ]
    .concat();
    assert_eq!(proof, expected, "384-bit query and sibling order");
    let cu = merkle.accept(&proof);
    println!("LiteSVM: 384-bit multiproof accepted ({cu} CU)");
    merkle.negative_corpus(&proof, InstructionError::InvalidAccountData);
}
