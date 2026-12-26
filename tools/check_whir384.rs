---
[package]
edition = "2024"

[dependencies]
litesvm = "=0.18.3"
solana-address = "=2.8.0"
solana-compute-budget-interface = "=3.1.0"
solana-instruction = "=3.5.1"
solana-instruction-error = "=2.5.0"
solana-keypair = "=3.1.2"
solana-message = "=4.6.0"
solana-signer = "=3.0.1"
solana-system-interface = { version = "=3.3.0", features = ["bincode"] }
solana-transaction = "=4.3.0"
solana-transaction-error = "=3.4.0"

[profile.dev]
debug = 0
---
// SPDX-License-Identifier: AGPL-3.0-only
//! cargo +nightly -Zscript tools/check_whir384.rs aurora_whir384.so fixture.bin [fixture2.bin ...]
//! Generate fixtures with tools/GenerateWhir384.lean. Every mutation is
//! submitted as a signed instruction to the same deployed program.
//! Set WHIR384_TRACE to record public packets and verdicts for CheckWhir384.lean.

use litesvm::{LiteSVM, types::TransactionResult};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_system_interface::instruction::create_account;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;

const STATE: usize = 160;
const PUBLIC: usize = 120;
const PROOF: usize = 976;
const BAD: InstructionError = InstructionError::InvalidAccountData;
const INVALID: InstructionError = InstructionError::Custom(1);

fn submit(
    vm: &mut LiteSVM,
    payer: &Keypair,
    signers: &[&Keypair],
    ix: &[Instruction],
) -> TransactionResult {
    vm.expire_blockhash();
    let message = Message::new(ix, Some(&payer.pubkey()));
    let mut keys = vec![payer];
    keys.extend_from_slice(signers);
    let tx = Transaction::new(&keys, message, vm.latest_blockhash());
    let size = 1 + 64 * tx.signatures.len() + tx.message_data().len();
    assert!(size <= 1232, "transaction is {size} bytes");
    vm.send_transaction(tx)
}

fn record(trace: &mut Vec<u8>, accepted: bool, pins: &[u8], instruction: &[u8]) {
    assert_eq!(pins.len(), PUBLIC);
    assert_eq!(instruction.len(), 8 + PROOF);
    trace.push(u8::from(accepted));
    trace.extend_from_slice(pins);
    trace.extend_from_slice(&instruction[8..]);
}

fn run(vm: &mut LiteSVM, id: Address, fixture: &[u8], trace: &mut Vec<u8>) {
    assert_eq!(fixture.len(), PUBLIC + PROOF);
    let (public, proof) = fixture.split_at(PUBLIC);
    let ledger = Keypair::new();
    let owner = Keypair::new();
    let other = Keypair::new();
    vm.airdrop(&owner.pubkey(), 200_000_000).unwrap();
    vm.airdrop(&other.pubkey(), 1_000_000).unwrap();
    let state = ledger.pubkey();
    let create = create_account(
        &owner.pubkey(),
        &state,
        vm.minimum_balance_for_rent_exemption(STATE),
        STATE as u64,
        &id,
    );
    let mut init = Instruction {
        program_id: id,
        accounts: vec![
            AccountMeta::new(state, true),
            AccountMeta::new_readonly(owner.pubkey(), true),
        ],
        data: [0u64.to_le_bytes().as_slice(), public].concat(),
    };
    submit(vm, &owner, &[&ledger], &[create]).unwrap();
    let empty = vm.get_account(&state).unwrap();
    assert_eq!(empty.owner, id);
    assert_eq!(empty.data, vec![0; STATE]);

    let mut unsigned = init.clone();
    unsigned.accounts[0].is_signer = false;
    let err = submit(vm, &owner, &[], &[unsigned]).unwrap_err();
    assert_eq!(err.err, TransactionError::InstructionError(0, BAD));
    assert_eq!(vm.get_account(&state).unwrap(), empty);
    submit(vm, &owner, &[&ledger], &[init.clone()]).unwrap();
    let before = vm.get_account(&state).unwrap();
    assert_eq!(&before.data[..8], &1u64.to_le_bytes());
    assert_eq!(&before.data[8..128], public);
    assert_eq!(&before.data[128..], owner.pubkey().as_ref());

    let pin = init.clone();
    init.data[8] ^= 1;
    let err = submit(vm, &owner, &[&ledger], &[init]).unwrap_err();
    assert_eq!(err.err, TransactionError::InstructionError(0, BAD));
    assert_eq!(vm.get_account(&state).unwrap(), before);
    let verify = Instruction {
        program_id: id,
        accounts: vec![
            AccountMeta::new(state, false),
            AccountMeta::new_readonly(owner.pubkey(), true),
        ],
        data: [1u64.to_le_bytes().as_slice(), proof].concat(),
    };
    let budget = ComputeBudgetInstruction::set_compute_unit_limit(1_400_000);
    let mut reject =
        |vm: &mut LiteSVM, actor: &Keypair, ix: Instruction, error: InstructionError| {
            let target = ix.accounts[0].pubkey;
            let prior = vm.get_account(&target).unwrap();
            let result = submit(vm, actor, &[], &[budget.clone(), ix.clone()]);
            let err = result.expect_err("mutated opening accepted");
            assert_eq!(
                err.err,
                TransactionError::InstructionError(1, error.clone()),
                "{:?}",
                err.meta.logs
            );
            assert_eq!(vm.get_account(&target).unwrap(), prior);
            if error == INVALID {
                record(trace, false, &prior.data[8..128], &ix.data);
            }
        };
    let mut foreign = verify.clone();
    foreign.accounts[1].pubkey = other.pubkey();
    reject(vm, &other, foreign, BAD);
    let mut readonly = verify.clone();
    readonly.accounts[0].is_writable = false;
    reject(vm, &owner, readonly, BAD);
    let mut short = verify.clone();
    short.data.pop();
    reject(vm, &owner, short, BAD);
    let mut long = verify.clone();
    long.data.push(0);
    reject(vm, &owner, long, BAD);

    // A signer cannot rotate a different state, even with a genuine opening.
    // Pin each one-bit variation through System CreateAccount and a signed init.
    for i in 0..PUBLIC / 8 {
        let changed = Keypair::new();
        let mut pins = pin.clone();
        pins.accounts[0].pubkey = changed.pubkey();
        pins.data[8 + 8 * i + 7] ^= 0x80;
        let make = create_account(
            &owner.pubkey(),
            &changed.pubkey(),
            vm.minimum_balance_for_rent_exemption(STATE),
            STATE as u64,
            &id,
        );
        submit(vm, &owner, &[&changed], &[make, pins]).unwrap();
        let mut wrong = verify.clone();
        wrong.accounts[0].pubkey = changed.pubkey();
        reject(vm, &owner, wrong, INVALID);
    }
    let mut unsigned = verify.clone();
    unsigned.accounts[1].is_signer = false;
    // The separate fee payer adds a key. The missing authority signature is
    // checked at entry, so this case fits the default compute budget.
    let err = submit(vm, &other, &[], &[unsigned]).unwrap_err();
    assert_eq!(err.err, TransactionError::InstructionError(0, BAD));
    assert_eq!(vm.get_account(&state).unwrap(), before);

    // Hit each transcript limb including the full width of each sibling.
    let mut flips = 0;
    for i in 0..PROOF / 8 {
        for bit in [0usize, 63] {
            let mut bad = verify.clone();
            bad.data[8 + 8 * i + bit / 8] ^= 1 << (bit % 8);
            reject(vm, &owner, bad, INVALID);
            flips += 1;
        }
    }

    let ok = submit(vm, &owner, &[], &[budget.clone(), verify.clone()]).unwrap();
    let mut expected = before;
    expected.data[..8].copy_from_slice(&2u64.to_le_bytes());
    assert_eq!(vm.get_account(&state).unwrap(), expected);
    reject(vm, &owner, verify.clone(), BAD);
    record(trace, true, &expected.data[8..128], &verify.data);
    println!(
        "PASS Scaled384, {} CU, {flips} proof mutations, 15 altered public pins, pinning, size, authority and replay checks",
        ok.compute_units_consumed
    );
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let elf = std::fs::read(args.next().expect("expected program ELF path")).unwrap();
    let mut vm = LiteSVM::new();
    let id = Address::new_unique();
    vm.add_program(id, &elf).unwrap();
    let paths: Vec<_> = args.collect();
    assert!(!paths.is_empty(), "expected at least one generated fixture");
    let mut trace = Vec::new();
    for path in paths {
        run(&mut vm, id, &std::fs::read(path).unwrap(), &mut trace);
    }
    if let Some(path) = std::env::var_os("WHIR384_TRACE") {
        std::fs::write(path, trace).unwrap();
    }
}
