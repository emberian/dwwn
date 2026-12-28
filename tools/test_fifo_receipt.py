#!/usr/bin/env python3
"""Run the old issuer and indexed receiver across a process boundary."""

from pathlib import Path
import subprocess
import tempfile

BIN = Path(__file__).resolve().parents[1] / ".lake" / "build" / "bin"


def run(tool, *args, accepted=True):
    result = subprocess.run([BIN / tool, *args], capture_output=True, text=True)
    want = 0 if accepted else 1
    if result.returncode != want:
        raise RuntimeError(f"{tool} {args} returned {result.returncode}, expected {want}\n"
                           f"{result.stdout}{result.stderr}")
    return result.stdout


def main():
    with tempfile.TemporaryDirectory(dir=".") as scratch:
        root = Path(scratch)
        receipts = {}
        for who, amounts in [("alice", (1, 1)), ("bob", (0, 20))]:
            pin, proof = root / f"{who}.pin", root / f"{who}.proof"
            run("aurora-prove", "--fifo-exit-demo", who, "--emit-pin", pin, "--out", proof)
            if pin.stat().st_size != 288 or proof.stat().st_size == 0:
                raise RuntimeError("Incomplete receipt")
            receipts[who] = pin, proof
            answer = run("aurora-verify", "--fifo-exit-demo", who, "--pin", pin, "--proof", proof)
            if f"proceeds={amounts[0]} refund={amounts[1]} replay=refused" not in answer:
                raise RuntimeError(f"Unexpected payment: {answer}")
            print(answer.strip())

        def refuse(who, pin, proof):
            run("aurora-verify", "--fifo-exit-demo", who, "--pin", pin, "--proof", proof,
                accepted=False)

        pin, proof = receipts["alice"]
        other_pin, other_proof = receipts["bob"]
        refuse("bob", pin, proof)
        refuse("alice", other_pin, proof)
        refuse("alice", pin, other_proof)
        raw = proof.read_bytes()
        changed = root / "changed"
        for data in (raw[:-1], raw + b"\x00", bytes([raw[0] ^ 1]) + raw[1:],
                     raw[:-1] + bytes([raw[-1] ^ 1])):
            changed.write_bytes(data)
            refuse("alice", pin, changed)
        roots = pin.read_bytes()
        for i in range(0, len(roots), 48):
            changed.write_bytes(roots[:i] + bytes([roots[i] ^ 1]) + roots[i + 1:])
            refuse("alice", changed, proof)
        print("PASS mismatched holders, substituted pins, and altered proofs refused")


if __name__ == "__main__":
    main()
