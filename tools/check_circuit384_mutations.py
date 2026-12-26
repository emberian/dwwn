#!/usr/bin/env python3
"""Linux-only proof dependency check for the 384-bit circuit receiver.

Run with lake env python3 tools/check_circuit384_mutations.py [repository].
The source is assembled in memory for Lean's standard-input mode. Neither
the original Lean files nor the compiled modules are replaced.
"""

import argparse
import json
from pathlib import Path
import platform
import subprocess

CHECK = "theorem verifyCircuitDynamic384_eq_interactive "
BODIES = {
    "zerocheck": (
        "  verifyCircuitZerocheck gf192RingModel s.circuit s.pubInputs τ (tr.map Prod.snd)\n"
        "    (fun _ _ _ => checkTerminal s root τ seed z sigma stages) ⟨tr,o⟩",
        "  checkTerminal s root τ seed z sigma stages (tr.map Prod.snd) o",
    ),
    "WHIR": (
        "  let l := terminal s τ seed xs o z\n"
        "  let ms := maskBatchSeed seed o z sigma\n"
        "  let γ := Scaled384.outside ms\n"
        "  verifyScheduled s.depth s.depth 2 s.queries ms l.terms\n"
        "    (maskedTarget l.offset γ sigma) [gf192One, γ] root stages",
        "  true",
    ),
}


def assemble(repo):
    path = repo / "Aurora" / "Exec"
    core = (path / "CircuitDynamic.lean").read_text()
    experiment = (path / "CircuitExperiment.lean").read_text()
    # Re-elaborate the production definitions followed by the independent
    # interactive experiment. Exclude the prover lemmas to test this one
    # equality without unrelated downstream diagnostics.
    core = core[:core.index("theorem verifyCircuitDynamic384_opening ")]
    split = experiment.index("set_option autoImplicit")
    imports = experiment[:split].splitlines()
    if "public import Aurora.Exec.CircuitDynamic" not in imports:
        raise RuntimeError("Unexpected imports for the experiment")
    extra = [line for line in imports if line.startswith("public import ")
             and line != "public import Aurora.Exec.CircuitDynamic"]
    core = core.replace("module\n", "module\n" + "\n".join(extra) + "\n", 1)
    src = core + "\nend Aurora.Exec.Circuit384\nend\n" + experiment[split:]
    if src.count(CHECK) != 1:
        raise RuntimeError("Expected one typed verifier replay theorem")
    return src


def run(repo, name, src):
    result = subprocess.run(["lean", "--stdin", "--json"], input=src, cwd=repo,
                            text=True, capture_output=True, timeout=90)
    records = [json.loads(line) for line in result.stdout.splitlines() if line.strip()]
    errs = [d for d in records if d.get("severity") == "error"]
    if name == "control":
        if result.returncode or errs:
            raise RuntimeError("Control failed\n" + result.stdout + result.stderr)
        print("PASS unmodified production receiver and interactive replay", flush=True)
        return
    proof = src.index(":= by", src.index(CHECK))
    start_line = src.count("\n", 0, proof) + 1
    end_line = src.count("\n", 0, src.index("end Aurora.Exec.Circuit384", proof)) + 1
    if (result.returncode != 1 or len(errs) != 1
            or not start_line <= errs[0]["pos"]["line"] < end_line
            or "Tactic `rfl` failed" not in errs[0]["data"]
            or "is not definitionally equal to the right-hand side" not in errs[0]["data"]):
        raise RuntimeError(f"{name} mutation did not fail in the replay equality proof\n"
                           + result.stdout + result.stderr)
    print(f"PASS omitting {name} invalidates verifyCircuitDynamic384_eq_interactive "
          f"at line {errs[0]['pos']['line']}", flush=True)


def main():
    if platform.system() != "Linux":
        raise SystemExit("This check runs only on the Linux proof build host")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, default=Path.cwd(), nargs="?")
    repo = parser.parse_args().repository.resolve()
    src = assemble(repo)
    run(repo, "control", src)
    for name, (before, after) in BODIES.items():
        if src.count(before) != 1:
            raise RuntimeError(f"Expected exactly one {name} check body")
        run(repo, name, src.replace(before, after, 1))


if __name__ == "__main__":
    main()
