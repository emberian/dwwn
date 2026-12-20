#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["py-evm==0.12.1b1", "eth-hash[pycryptodome]"]
# ///
"""Replay the compiler's bound portal on a fresh, private Cancun chain.

    lake exe aurora-compile --target evm-deploy --out-dir out \
      --admin 0x7e5f4552091a69125d5dfcb7b8c2659029395bdf \
      --initial-root 0xd2c3953d6545d7fa60eb59dee7f96a01d055f4608a5da8cafa51cf006f798036
    uv run tools/check_portal_evm.py --artifacts out

The explicit admin is a public test identity. Never use it for real funds.
For the optional boundary suite, also generate the constructor fixtures.

    lake env lean --run tools/CheckCancunConstructor.lean out
    lake env lean --run tools/CheckCancunShell.lean out
    uv run tools/check_portal_evm.py --artifacts out --constructors out --shells out

Only EOAs are funded by the harness. The actual constructor initializes every
contract slot, including when the immediate creator is another contract.
"""

import argparse
import struct
from pathlib import Path

import rlp
from eth.db.atomic import AtomicDB
from eth.exceptions import OutOfGas, ReservedBytesInCode, Revert
from eth.rlp.accounts import Account
from eth.vm.chain_context import ChainContext
from eth.vm.forks.cancun import CancunVM
from eth.vm.forks.cancun.headers import CancunBlockHeader
from eth.vm.message import Message
from eth.vm.transaction_context import BaseTransactionContext
from eth_hash.auto import keccak
from eth_keys import keys
from trie import HexaryTrie


HEADER = CancunBlockHeader(difficulty=0, block_number=1, gas_limit=30_000_000, timestamp=1)
CHAIN = ChainContext(1)
ADMIN, CREATOR = (keys.PrivateKey(i.to_bytes(32, "big")) for i in (1, 2))
ADMIN_ADDRESS = ADMIN.public_key.to_canonical_address()
ADMIN_WORD = int.from_bytes(ADMIN_ADDRESS, "big")
OLD = struct.pack("<4Q", 7, 11, 77, 76)
SIB0, SIB1 = b"\x11" * 32, b"\x22" * 32
EIP170_MAX = 24_576
EIP3860_MAX = 49_152


def word(n):
    return n.to_bytes(32, "big")


def root(leaf, sib0=SIB0, sib1=SIB1):
    return keccak(sib1 + keccak(leaf + sib0 + b"\x01") + b"\x01")


def challenge(old):
    # encodeNatLimbs 0 has zero limbs, encodeNatLimbs 5 has one limb.
    frame = b"AURFS001" + struct.pack("<3Q", 0, 1, 5) + old + struct.pack("<Q", 0x4155524F5241)
    return int.from_bytes(keccak(frame)[:8], "little")


def replacement(old, a, b):
    return struct.pack("<4Q", a, b, a * b, 3 * a + 5 * b + challenge(old))


def packet(old, new, epoch, sib0=SIB0, sib1=SIB1):
    return old + sib0 + sib1 + new + word(epoch) + root(new, sib0, sib1)


def fresh():
    db = AtomicDB()
    state = CancunVM.build_state(db, HEADER, CHAIN)
    for key in (ADMIN, CREATOR):
        state.set_balance(key.public_key.to_canonical_address(), 10**20)
    state.persist()
    return db, state


def check_result(result, error=None, *, returns=False):
    if result.is_error != (error is not None) or (error and not isinstance(result.error, error)):
        raise AssertionError((error, result.error if result.is_error else "success"))
    if not returns and result.output:
        raise AssertionError(f"Unexpected return data {result.output.hex()}")


def transaction(state, key, to, data, error=None, *, value=0, budget=None, returns=False):
    sender = key.public_key.to_canonical_address()

    def sign(gas):
        return CancunVM.create_unsigned_transaction(
            nonce=state.get_nonce(sender), gas_price=10**9, gas=gas, to=to, data=data, value=value
        ).as_signed_transaction(key, chain_id=1)

    tx = sign(12_000_000)
    if budget is not None:
        # The transaction's intrinsic gas is separate from the initcode
        # word charge, executed instructions and post-RETURN code deposit.
        tx = sign(tx.intrinsic_gas + budget)
    state.lock_changes()
    result = state.apply_transaction(tx)
    check_result(result, error, returns=returns or (not to and error is None))
    state.persist()
    return result


def check_storage(db, state, address, slots):
    # Compare the complete storage trie so any extra write also fails.
    storage = HexaryTrie({})
    for slot, value in enumerate(slots):
        if value:
            storage[keccak(word(slot))] = rlp.encode(value)
    accounts = HexaryTrie(db, state.state_root)
    account = rlp.decode(accounts[keccak(address)], Account)
    if account.balance or account.storage_root != storage.root_hash:
        actual = [state.get_storage(address, i) for i in range(len(slots))]
        raise AssertionError(("unexpected portal state", slots, actual, account.balance))


def frame_gas(n):
    words = (n + 31) // 32
    # Value guard, installer, copying, memory expansion and code deposit.
    return 19 + 16 + 3 * words + 3 * words + words**2 // 512 + 200 * n


def deployment_cost(initcode, code, extra=0):
    return 2 * ((len(initcode) + 31) // 32) + frame_gas(len(code)) + extra


def require_creation(state, initcode, code, budget):
    created = transaction(state, CREATOR, b"", initcode, budget=budget)
    address = created.msg.storage_address
    if created.output != code or state.get_code(address) != code:
        raise AssertionError("CREATE did not install the exact runtime")
    if created.get_gas_remaining() or created.get_gas_used() != budget:
        raise AssertionError(("CREATE gas mismatch", created.get_gas_used(), budget))
    return address


def reject_creation(state, initcode, error, **kwargs):
    failure = transaction(state, CREATOR, b"", initcode, error, **kwargs)
    if state.account_exists(failure.msg.storage_address):
        raise AssertionError("Failed CREATE left an account, storage or balance")


def boundaries(directory):
    db, state = fresh()
    for n in (0, 1, 31, 32, 33, 255, 256, 257, 471, EIP170_MAX - 1, EIP170_MAX):
        data = (directory / f"create_{n}.bin").read_bytes()
        priced = int((directory / f"create_{n}.gas").read_text())
        code = bytes(i % 256 for i in range(n))
        if priced != frame_gas(n) or len(data) != n + 20:
            raise AssertionError(("compiler price or envelope", n, priced, len(data)))
        budget = deployment_cost(data, code)
        require_creation(state, data, code, budget)
        reject_creation(state, data, OutOfGas, budget=budget - 1)
        reject_creation(state, data, Revert, value=1)
        if n == 1:
            reject_creation(state, data[:-1] + b"\xef", ReservedBytesInCode)
    # Keep the constructor's copier but extend PUSH2 length and payload by
    # one to exercise the VM's independent post-RETURN code-size check.
    if data[9:12] != bytes.fromhex("616000"):
        raise AssertionError("Unexpected maximum-size installer")
    oversized = data[:10] + (EIP170_MAX + 1).to_bytes(2, "big") + data[12:] + b"\0"
    reject_creation(state, oversized, OutOfGas)
    extended = (directory / "create_49152_init.bin").read_bytes()
    if len(extended) != EIP3860_MAX:
        raise AssertionError("Missing exact EIP-3860 boundary")
    # Additional preamble consists entirely of one-gas JUMPDESTs.
    extra = len(extended) - len(code) - 20
    require_creation(state, extended, code, deployment_cost(extended, code, extra))
    installer = (directory / "create_pins.bin").read_bytes()
    fixture = bytes.fromhex("34156008575f5ffd5b00")
    quote = int((directory / "create_pins.gas").read_text())
    if quote != 44_212 + frame_gas(len(fixture)):
        raise AssertionError("Incorrect two-slot constructor gas")
    cost = deployment_cost(installer, fixture, extra=44_212)
    address = require_creation(state, installer, fixture, cost)
    check_storage(db, state, address, [2**255 + 17, 2**159 + 13, 0])
    reject_creation(state, installer, OutOfGas, budget=cost - 1)
    reject_creation(state, installer, Revert, value=1)
    try:
        transaction(state, CREATOR, b"", extended + b"\0")
    except OutOfGas as err:
        if "EIP-3860" not in str(err):
            raise
    else:
        raise AssertionError("Oversized initcode accepted")
    print("High-bit pins, exact and one-less CREATE gas, EIP-170, EIP-3541 and EIP-3860 passed")

def deploy_via_factory(state, initcode, code):
    # Create a factory through an ordinary signed transaction. Runtime copies
    # all calldata, executes CREATE with zero value, and returns the address.
    guard = bytes.fromhex("34156008575f5ffd5b")
    factory_code = guard + bytes.fromhex("365f5f37365f5ff05f5260205ff3")
    envelope = bytes([0x60, len(factory_code), 0x80, 0x60, len(guard) + 9, 0x5F, 0x39, 0x5F, 0xF3])
    factory = transaction(state, CREATOR, b"", guard + envelope + factory_code).msg.storage_address
    invocation = transaction(state, CREATOR, factory, initcode, returns=True)
    if len(invocation.children) != 1:
        raise AssertionError("Factory did not perform one CREATE")
    child = invocation.children[0]
    check_result(child, returns=True)
    address = child.msg.storage_address
    if (child.msg.sender != factory or child.output != code or state.get_code(address) != code
            or invocation.output != bytes(12) + address):
        raise AssertionError("Factory installation differs from direct deployment")
    return address, factory


def reject_frames(db, state, address, data, factory):
    # Work from cold storage. Leave the origin pinned to the admin on every
    # call, including the distinct factory and one-bit caller tests.
    header = HEADER.copy(state_root=state.state_root)

    def reject(payload, *, sender=ADMIN_ADDRESS, gas=120_000, error=Revert):
        trial = CancunVM.build_state(db, header, CHAIN)
        before = trial.state_root
        msg = Message(gas=gas, to=address, sender=sender, value=0, data=payload,
                      code=trial.get_code(address))
        result = trial.computation_class.apply_message(
            trial, msg, BaseTransactionContext(0, ADMIN_ADDRESS)
        )
        check_result(result, error)
        if trial.make_state_root() != before:
            raise AssertionError("State changed on rejection")

    for i in range(8 * len(data)):
        changed = bytearray(data)
        changed[i // 8] ^= 1 << (i % 8)
        reject(bytes(changed))

    reject(data, sender=ADMIN_ADDRESS[:-1] + bytes([ADMIN_ADDRESS[-1] ^ 1]))
    if factory is not None:
        reject(data, sender=factory)

    # Keep all untested fields valid, including the new Merkle root, so a
    # passing guard cannot accidentally mask an ignored arithmetic constraint.
    a, b = 7, 11
    c = a * b
    d = 3 * a + 5 * b + challenge(OLD)
    untagged = b"AURFS001" + struct.pack("<3Q", 0, 1, 4) + OLD
    for words in (
        (a, b, c, 3 * a + 5 * b + int.from_bytes(keccak(untagged)[:8], "little")),
        (a, b, c ^ 1, d),
        (a, b, c, d ^ 1),
        (a, b, c, 3 * a + 5 * b),
        (1 << 32, 1 << 32, 0, 8 * (1 << 32) + challenge(OLD)),
        (1 << 63, 0, 0, (3 * (1 << 63) + challenge(OLD)) % (1 << 64)),
    ):
        reject(packet(OLD, struct.pack("<4Q", *words), 0))
    good = replacement(OLD, a, b)
    reject(packet(OLD, good, 0, SIB1, SIB0))
    reject(packet(OLD, good, 0, bytes(32), SIB1))
    reject(packet(OLD, good, 0, SIB0, bytes(32)))
    reject(packet(OLD, OLD, 0))
    reject(packet(OLD, good, 2**256 - 1))
    for invalid in (b"", data[:32], data[:-32], data[:-1], data + b"\0", data + word(0)):
        reject(invalid)

    # Repeat with one unit less than the cold successful path. In particular
    # sufficient gas for the first SSTORE must not leak a partial commit.
    trial = CancunVM.build_state(db, header, CHAIN)
    ok = transaction(trial, ADMIN, address, data)
    reject(data, gas=ok.get_gas_used() - 1, error=OutOfGas)


def exercise(code, initcode, *, via_factory):
    db, state = fresh()
    if not (code.startswith(b"\x34\x15") and initcode.startswith(b"\x34\x15")):
        raise AssertionError("Missing CALLVALUE ISZERO at entry")
    if len(code) > EIP170_MAX or len(initcode) > EIP3860_MAX or not initcode.endswith(code):
        raise AssertionError("Bad constructor envelope")
    if via_factory:
        address, factory = deploy_via_factory(state, initcode, code)
    else:
        factory = None
        # Two cold zero-to-nonzero SSTOREs, each preceded by two PUSHes.
        budget = deployment_cost(initcode, code, extra=2 * 22_106)
        reject_creation(state, initcode, Revert, value=1)
        reject_creation(state, initcode, OutOfGas, budget=budget - 1)
        invalid = initcode[:-len(code)] + b"\xef" + code[1:]
        reject_creation(state, invalid, ReservedBytesInCode)
        address = require_creation(state, initcode, code, budget)

    old = OLD
    gas = []
    pairs = [(1, 2), (7, 11), (2**32 - 1, 2**32 - 1), (0, 0), (19, 29)]
    for epoch, (a, b) in enumerate(pairs):
        new = replacement(old, a, b)
        path = packet(old, new, epoch)
        slots = [int.from_bytes(root(old), "big"), ADMIN_WORD, epoch]
        check_storage(db, state, address, slots)
        if epoch == 0:
            reject_frames(db, state, address, path, factory)
            transaction(state, ADMIN, address, path, Revert, value=1)
            transaction(state, CREATOR, address, path, Revert)
            check_storage(db, state, address, slots)
        else:
            # Correct old opening with a stale epoch.
            transaction(state, ADMIN, address, packet(old, new, epoch - 1), Revert)
            # Correct epoch and valid arithmetic, but stale transcript challenge.
            wrong_challenge = replacement(OLD, a, b)
            transaction(state, ADMIN, address, packet(old, wrong_challenge, epoch), Revert)
            check_storage(db, state, address, slots)
        accepted = transaction(state, ADMIN, address, path)
        gas.append(accepted.get_gas_used())
        after = [int.from_bytes(root(new), "big"), ADMIN_WORD, epoch + 1]
        check_storage(db, state, address, after)
        transaction(state, ADMIN, address, path, Revert)
        check_storage(db, state, address, after)
        old = new
    mode = "factory" if via_factory else "direct"
    print(f"{mode} CREATE {len(initcode)} bytes, runtime {len(code)} bytes, "
          f"{len(gas)} rotations at {gas} gas, {8 * len(path)} bit flips, "
          "path, arithmetic, caller, value, replay and gas rollback passed")


def verifier(name, code, initcode, valid, invalid):
    db, state = fresh()
    if not (code.startswith(b"\x34\x15") and initcode.startswith(b"\x34\x15")):
        raise AssertionError(f"{name} missing CALLVALUE ISZERO")
    if not initcode.endswith(code):
        raise AssertionError(f"{name} missing runtime suffix")
    reject_creation(state, initcode, Revert, value=1)
    budget = deployment_cost(initcode, code)
    address = require_creation(state, initcode, code, budget)
    success = transaction(state, ADMIN, address, valid, returns=True)
    if success.output != word(1):
        raise AssertionError(f"{name} did not return ABI true")
    used = success.get_gas_used()
    transaction(state, ADMIN, address, valid, Revert, value=1)
    transaction(state, ADMIN, address, valid, OutOfGas, budget=used - 1)
    for data in [*invalid, valid[:-1], valid + b"\0"]:
        transaction(state, ADMIN, address, data, Revert)
    check_storage(db, state, address, [])
    print(f"{name} CREATE {len(initcode)} bytes, runtime {len(code)} bytes, "
          f"valid proof {used} gas, {len(invalid)} mutations, lengths, value and meter passed")


def steiner(directory):
    code = (directory / "aurora_steiner384_runtime.bin").read_bytes()
    initcode = (directory / "aurora_steiner384_init.bin").read_bytes()
    # Query leaves 0, 1, 3. The only missing sibling is leaf 2. Each
    # digest has six numerical u64 lanes serialized big-endian.
    leaves = [struct.pack(">6Q", *range(6 * i + 1, 6 * i + 7)) for i in range(3)]
    leaves.append(struct.pack(">6Q", 19, 20, 21, 22, 23, 2**64 - 1))
    packet = b"".join(leaves[i] for i in (0, 1, 3, 2))
    if packet != (directory / "aurora_steiner384_input.bin").read_bytes():
        raise AssertionError("Compiler emitted a noncanonical Steiner packet")
    invalid = [b"".join(leaves), packet[:-48], packet + leaves[2]]
    for i in range(24):
        changed = bytearray(packet)
        changed[8 * i + 7] ^= 1
        invalid.append(bytes(changed))
    verifier("Steiner384", code, initcode, packet, invalid)


def shells(directory):
    # Independent permutation arithmetic from the leaf-frame test computes
    # the 128-byte-rate core profile. The EVM native profile uses Keccak-256.
    from check_leaf_frames import permute

    def lanes(*words):
        return struct.pack("<4Q", *words)

    sib0 = lanes(0x55, 0x66, 0x77, 0x88)
    sib1 = lanes(0x99, 0xAA, 0xBB, 0xCC)
    boundary = root(lanes(0x11, 0x22, 0x33, 0x44), sib0, sib1)
    absorbed = boundary + b"".join(map(word, (7, 11, 77, 76)))
    counts = struct.pack("<2Q", 4, 8)

    def dynamic(leaf):
        proof = leaf + sib0
        return counts + keccak(proof + b"\x01") + proof

    vectors = {"merkle": OLD + sib0 + sib1, "native": absorbed,
               "core": absorbed, "dyn": dynamic(OLD)}
    for name, valid in vectors.items():
        if valid != (directory / f"{name}.ok").read_bytes():
            raise AssertionError(f"{name} serialization mismatch")
        negative = [(directory / f"{name}.bad").read_bytes()]
        for i in range(0, len(valid), 8):
            changed = bytearray(valid)
            changed[i] ^= 1
            negative.append(bytes(changed))
        if name == "dyn":
            # Recompute both public root and valid arithmetic. Only the
            # squeeze constraints now distinguish this packet from the fixture.
            negative.append(dynamic(lanes(1, 2, 2, 13)))
            negative.append(struct.pack("<2Q", 5, 7) + valid[16:])
        verifier(name, (directory / f"{name}.bin").read_bytes(),
                 (directory / f"{name}.init").read_bytes(), valid, negative)

    frame = b"AURFS001" + struct.pack("<3Q", 0, 1, 4) + OLD
    state = list(struct.unpack("<8Q", frame)) + [0] * 17
    state[8] = 6
    state[15] = 1 << 63
    permute(state)
    answers = {"native": int.from_bytes(keccak(frame)[:8], "little"), "core": state[0]}
    for name, expected in answers.items():
        if int((directory / f"{name}.challenge").read_text()) != expected:
            raise AssertionError(f"{name} transcript challenge mismatch")
        db, chain_state = fresh()
        initcode = (directory / f"{name}_wrong.init").read_bytes()
        code = (directory / f"{name}_wrong.bin").read_bytes()
        address = require_creation(chain_state, initcode, code, deployment_cost(initcode, code))
        transaction(chain_state, ADMIN, address, absorbed, Revert)
        check_storage(db, chain_state, address, [])
    print("Native and core transcript challenges matched and one-bit answer controls reverted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", required=True, type=Path,
                        help="aurora-compile --target evm-deploy directory")
    parser.add_argument("--constructors", type=Path,
                        help="additional CheckCancunConstructor fixture directory")
    parser.add_argument("--shells", type=Path, help="additional CheckCancunShell fixture directory")
    args = parser.parse_args()
    code = (args.artifacts / "aurora_portal_runtime.bin").read_bytes()
    initcode = (args.artifacts / "aurora_portal_init.bin").read_bytes()
    exercise(code, initcode, via_factory=False)
    exercise(code, initcode, via_factory=True)
    steiner(args.artifacts)
    if args.constructors is not None:
        boundaries(args.constructors)
    if args.shells is not None:
        shells(args.shells)


if __name__ == "__main__":
    main()
