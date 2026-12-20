#!/usr/bin/env python3
"""Aurora backend-priced bounded-frontier cut search and replay.

This mirrors Aurora.Rewrite.CutSearch on fixed topological orders. The
loop benchmark supplies the folded graph whose derivation is proved in
Aurora.Rewrite.CutDpSearch. Python checks cut placement on that graph.
  - Benchmark 1 (`gf192_mul`): GF(2^192) Ext3 multiplication (9 -> 3 committed cells at D = 2)
  - Benchmark 1C (`gf192_chain_mul`): degree-three product (18 -> 6 committed cells)
  - Benchmark 2 (`alu_mux_loop`): RV64 / sBPF guarded ALU-mux loop (12 -> 1 committed cell)
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from typing import Dict, List, Literal, Optional, Tuple, TypedDict, Union


@dataclass(frozen=True)
class PolNode:
    op: str
    args: Tuple[int, ...]
    pol: str  # "pos" (committed cell) or "neg" (virtual wire)


@dataclass(frozen=True)
class PolDag:
    name: str
    nodes: Tuple[PolNode, ...]
    outputs: Tuple[int, ...]


def is_compound(op: str) -> bool:
    return op not in ("input", "const")


def raw_deg_of_op(op: str, args: Tuple[int, ...], deg_lookup) -> int:
    if op == "input":
        return 1
    if op == "const":
        return 0
    if op in ("add", "sub"):
        return max(deg_lookup(args[0]), deg_lookup(args[1]))
    if op == "scale":
        return deg_lookup(args[0])
    if op == "mul":
        return deg_lookup(args[0]) + deg_lookup(args[1])
    if op == "mux":
        return 1 + max(deg_lookup(args[1]), deg_lookup(args[2]))
    raise ValueError(f"unknown op: {op}")


def sweep_metrics(dag: PolDag, cut_mask: List[bool], max_deg: Optional[int] = None) -> Dict[str, object]:
    out_degs: List[int] = []
    max_raw = 0
    committed = 0
    ok = True
    for i, nd in enumerate(dag.nodes):
        d_raw = raw_deg_of_op(nd.op, nd.args, lambda u: out_degs[u] if u < len(out_degs) else 0)
        is_cut = cut_mask[i]
        d_out = 1 if is_cut else d_raw
        out_degs.append(d_out)
        if d_raw > max_raw:
            max_raw = d_raw
        if is_cut:
            committed += 1
        if max_deg is not None and max(d_raw, d_out) > max_deg:
            ok = False
    return {
        "committedCells": committed,
        "maxDegree": max(1, max_raw),
        "maxRawDeg": max_raw,
        "wcet": len(dag.nodes),
        "ok": ok,
    }


# Cell and degree prices in Rewrite.Cert.priceMetricsForBackend. CutAssign's
# metrics leave lookup ports, bridge cuts and transcript squeezes at zero.
DEFAULT_BACKEND = "binPcsCwyz26"
_FIXED = {
    "clearWitness": (0, 0),
    "voleInTheHead": (8, 2),
    DEFAULT_BACKEND: (24, 6),
    "whirLiftWhir": (20, 8),
    "tensorZoda": (16, 10),
}
_LATTICE = {"akitaWhiteout": (6, 4), "payPerSupportAjtai": (5, 3), "coLatticeThresholdMpc": (8, 4)}
_HIDING = {"unblindedRaw": 0, "whiteoutStatHiding": 12, "mpcSecretShared": 18}
BACKENDS = (*_FIXED, *_LATTICE)


def price_metrics_for_backend(metrics, backend=DEFAULT_BACKEND, *, kappa=2, hiding="unblindedRaw"):
    """Price a DAG sweep under the requested Lean backend family."""
    if backend in _FIXED:
        cell_price, degree_price = _FIXED[backend]
        rank, overhead = 1, 0
    elif backend in _LATTICE and hiding in _HIDING and type(kappa) is int and kappa >= 0:
        cell_price, degree_price = _LATTICE[backend]
        rank, overhead = max(kappa, 2), _HIDING[hiding]
    else:
        raise ValueError(f"Invalid backend specification {backend=} {kappa=} {hiding=}")
    return metrics["wcet"] + overhead + rank * (
        cell_price * metrics["committedCells"] + degree_price * metrics["maxDegree"]
    )


class VerifiedCandidate(TypedDict):
    kind: Literal["verifiedCandidate"]
    cutMask: List[bool]
    maxDeg: int
    committedCells: int
    backendCost: int
    usedExactFpt: Literal[True]
    maxFrontier: int


class Unknown(TypedDict):
    kind: Literal["unknown"]
    reason: Literal["widthExceeded", "emptyFrontier", "replayFailed"]


CutSearchResult = Union[VerifiedCandidate, Unknown]


def well_scoped(dag: PolDag) -> bool:
    """Mirror PolDag.isWellScoped. A mux guard names a selector port."""
    for i, nd in enumerate(dag.nodes):
        if nd.pol not in ("pos", "neg") or any(type(a) is not int for a in nd.args):
            return False
        if nd.op in ("input", "const"):
            if len(nd.args) > 1 or (nd.op == "input" and nd.args and nd.args[0] < 0):
                return False
            continue
        if nd.op == "mux" and len(nd.args) == 3 and nd.args[0] >= 0:
            reads = nd.args[1:]
        elif nd.op == "scale" and len(nd.args) == 1:
            reads = nd.args
        elif nd.op in ("add", "sub", "mul") and len(nd.args) == 2:
            reads = nd.args
        else:
            return False
        if any(not 0 <= u < i for u in reads):
            return False
    return all(type(o) is int and 0 <= o < len(dag.nodes) for o in dag.outputs)


def check_cut_assign(dag: PolDag, mask: List[bool], max_deg: int, commit_outputs: bool) -> bool:
    """Replay on the same graph, so operations and output order are unchanged by construction."""
    if (not well_scoped(dag) or len(mask) != len(dag.nodes) or type(commit_outputs) is not bool
            or type(max_deg) is not int or max_deg < 0):
        return False
    if not all(type(b) is bool for b in mask):
        return False
    if commit_outputs and not all(mask[i] for i in dag.outputs):
        return False
    return bool(sweep_metrics(dag, mask, max_deg)["ok"])


def compute_last_use(dag: PolDag) -> List[int]:
    n = len(dag.nodes)
    last_use = [0] * n
    for i, nd in enumerate(dag.nodes):
        if nd.op in ("add", "sub", "mul"):
            for u in nd.args:
                last_use[u] = max(last_use[u], i)
        elif nd.op == "scale":
            last_use[nd.args[0]] = max(last_use[nd.args[0]], i)
        elif nd.op == "mux":
            for u in nd.args[1:]:
                last_use[u] = max(last_use[u], i)
    return last_use


Frontier = Tuple[Tuple[int, int], ...]
# Predecessor pointers extend a partial mask in constant time.
MaskRev = Optional[Tuple[bool, "MaskRev"]]
FrontierTable = Dict[Tuple[Frontier, int], Tuple[int, MaskRev]]


def search_min_backend_cost_cuts(
    dag: PolDag,
    max_deg: int = 2,
    max_frontier_width: int = 6,
    commit_outputs: bool = True,
    backend: str = DEFAULT_BACKEND,
    *,
    kappa: int = 2,
    hiding: str = "unblindedRaw",
) -> CutSearchResult:
    """Minimize (backend price, cell count, peak raw degree) under the cap."""
    if (not well_scoped(dag) or type(commit_outputs) is not bool or type(max_deg) is not int
            or type(max_frontier_width) is not int or max_deg < 0 or max_frontier_width < 0):
        return {"kind": "unknown", "reason": "replayFailed"}
    last_use = compute_last_use(dag)
    outputs_set = set(dag.outputs)
    # At equal live degrees keep one minimum-cell prefix for each raw
    # maximum. A dead wire can still change the price of the final graph.
    table: FrontierTable = {((), 0): (0, None)}
    peak_w = 0

    for idx, nd in enumerate(dag.nodes):
        is_out = idx in outputs_set
        # A mandatory output cut can raise a constant's outgoing degree to one.
        is_live_after = idx < last_use[idx] and (is_compound(nd.op) or (commit_outputs and is_out))
        next_table: FrontierTable = {}

        for (front, max_raw), (cells, mask) in table.items():
            fmap = dict(front)

            def lookup(u: int) -> int:
                if u in fmap:
                    return fmap[u]
                return 0 if dag.nodes[u].op == "const" else 1

            d_raw = raw_deg_of_op(nd.op, nd.args, lookup)
            if d_raw > max_deg:
                continue
            pruned = tuple((u, d) for (u, d) in front if idx < last_use[u])

            if commit_outputs and is_out:
                choices = (True,)
            elif d_raw > 1:
                choices = (False, True)
            else:
                choices = (False,)

            for do_cut in choices:
                d_out = 1 if do_cut else d_raw
                if d_out > max_deg:
                    continue
                front_next = pruned + ((idx, d_out),) if is_live_after else pruned
                cells_next = cells + (1 if do_cut else 0)
                key = (front_next, max(max_raw, d_raw))
                prev = next_table.get(key)
                if prev is None or cells_next < prev[0]:
                    next_table[key] = (cells_next, (do_cut, mask))

        cur_peak = max((len(f) for f, _ in next_table), default=0)
        peak_w = max(peak_w, cur_peak)
        if cur_peak > max_frontier_width:
            return {"kind": "unknown", "reason": "widthExceeded"}
        if not next_table:
            return {"kind": "unknown", "reason": "emptyFrontier"}
        table = next_table

    # An infeasible input plan cannot provide an upper bound on the winning price.
    def rank(entry):
        (_, raw), (cells, _) = entry
        metrics = {"wcet": len(dag.nodes), "committedCells": cells, "maxDegree": max(1, raw)}
        return price_metrics_for_backend(metrics, backend, kappa=kappa, hiding=hiding), cells, raw

    winner = min(table.items(), key=rank)
    _, mask = winner[1]
    best_mask = []
    while mask is not None:
        bit, mask = mask
        best_mask.append(bit)
    best_mask.reverse()
    if not check_cut_assign(dag, best_mask, max_deg, commit_outputs):
        return {"kind": "unknown", "reason": "replayFailed"}
    metrics = sweep_metrics(dag, best_mask)
    price = price_metrics_for_backend(metrics, backend, kappa=kappa, hiding=hiding)
    if (price, metrics["committedCells"], metrics["maxRawDeg"]) != rank(winner):
        return {"kind": "unknown", "reason": "replayFailed"}
    return {
        "kind": "verifiedCandidate",
        "cutMask": best_mask,
        "maxDeg": max_deg,
        "committedCells": metrics["committedCells"],
        "backendCost": price,
        "usedExactFpt": True,
        "maxFrontier": peak_w,
    }


def build_gf192_mul_naive_dag() -> PolDag:
    nodes = (
        PolNode("input", (0,), "neg"),
        PolNode("input", (1,), "neg"),
        PolNode("input", (2,), "neg"),
        PolNode("input", (3,), "neg"),
        PolNode("input", (4,), "neg"),
        PolNode("input", (5,), "neg"),
        PolNode("mul", (1, 5), "pos"),
        PolNode("mul", (2, 4), "pos"),
        PolNode("mul", (2, 5), "pos"),
        PolNode("mul", (0, 3), "pos"),
        PolNode("add", (9, 6), "neg"),
        PolNode("add", (10, 7), "neg"),
        PolNode("mul", (0, 4), "pos"),
        PolNode("mul", (1, 3), "pos"),
        PolNode("add", (12, 13), "neg"),
        PolNode("add", (14, 6), "neg"),
        PolNode("add", (15, 7), "neg"),
        PolNode("add", (16, 8), "neg"),
        PolNode("mul", (0, 5), "pos"),
        PolNode("mul", (1, 4), "pos"),
        PolNode("add", (18, 19), "neg"),
        PolNode("mul", (2, 3), "pos"),
        PolNode("add", (20, 21), "neg"),
        PolNode("add", (22, 8), "neg"),
    )
    return PolDag(name="gf192_mul", nodes=nodes, outputs=(11, 17, 23))


def build_alu_mux_loop_dags(delta: int = 7, bad: int = 99) -> Tuple[PolDag, PolDag]:
    naive_nodes = (
        PolNode("input", (0,), "neg"),
        PolNode("const", (delta,), "neg"),
        PolNode("const", (bad,), "neg"),
        PolNode("add", (0, 1), "pos"),
        PolNode("add", (0, 2), "pos"),
        PolNode("mux", (0, 3, 4), "pos"),
        PolNode("add", (5, 1), "pos"),
        PolNode("add", (5, 2), "pos"),
        PolNode("mux", (0, 6, 7), "pos"),
        PolNode("add", (8, 1), "pos"),
        PolNode("add", (8, 2), "pos"),
        PolNode("mux", (0, 9, 10), "pos"),
        PolNode("add", (11, 1), "pos"),
        PolNode("add", (11, 2), "pos"),
        PolNode("mux", (0, 12, 13), "pos"),
    )
    folded_nodes = (
        PolNode("input", (0,), "neg"),
        PolNode("const", (4 * delta,), "neg"),
        PolNode("const", (4 * bad,), "neg"),
        PolNode("mux", (0, 1, 2), "neg"),
        PolNode("add", (0, 3), "pos"),
    )
    return (
        PolDag(name="alu_mux_loop_naive", nodes=naive_nodes, outputs=(14,)),
        PolDag(name="alu_mux_loop_folded", nodes=folded_nodes, outputs=(4,)),
    )


def build_gf192_chain_mul_naive_dag() -> PolDag:
    nodes = (
        PolNode("input", (0,), "neg"),
        PolNode("input", (1,), "neg"),
        PolNode("input", (2,), "neg"),
        PolNode("input", (3,), "neg"),
        PolNode("input", (4,), "neg"),
        PolNode("input", (5,), "neg"),
        PolNode("input", (6,), "neg"),
        PolNode("input", (7,), "neg"),
        PolNode("input", (8,), "neg"),
        PolNode("mul", (1, 5), "pos"),
        PolNode("mul", (2, 4), "pos"),
        PolNode("mul", (2, 5), "pos"),
        PolNode("mul", (0, 3), "pos"),
        PolNode("add", (12, 9), "neg"),
        PolNode("add", (13, 10), "neg"),
        PolNode("mul", (0, 4), "pos"),
        PolNode("mul", (1, 3), "pos"),
        PolNode("add", (15, 16), "neg"),
        PolNode("add", (17, 9), "neg"),
        PolNode("add", (18, 10), "neg"),
        PolNode("add", (19, 11), "neg"),
        PolNode("mul", (0, 5), "pos"),
        PolNode("mul", (1, 4), "pos"),
        PolNode("add", (21, 22), "neg"),
        PolNode("mul", (2, 3), "pos"),
        PolNode("add", (23, 24), "neg"),
        PolNode("add", (25, 11), "neg"),
        PolNode("mul", (14, 6), "pos"),
        PolNode("mul", (20, 8), "pos"),
        PolNode("add", (27, 28), "neg"),
        PolNode("mul", (26, 7), "pos"),
        PolNode("add", (29, 30), "neg"),
        PolNode("mul", (14, 7), "pos"),
        PolNode("add", (32, 28), "neg"),
        PolNode("add", (33, 30), "neg"),
        PolNode("mul", (20, 6), "pos"),
        PolNode("add", (34, 35), "neg"),
        PolNode("mul", (26, 8), "pos"),
        PolNode("add", (36, 37), "neg"),
        PolNode("mul", (14, 8), "pos"),
        PolNode("mul", (20, 7), "pos"),
        PolNode("add", (39, 40), "neg"),
        PolNode("mul", (26, 6), "pos"),
        PolNode("add", (41, 42), "neg"),
        PolNode("add", (43, 37), "neg"),
    )
    return PolDag(name="gf192_chain_mul", nodes=nodes, outputs=(31, 38, 44))


def _benchmark(name, theorem, dag, backend, before=None):
    baseline = before if before is not None else dag
    initial = sweep_metrics(baseline, [nd.pol == "pos" for nd in baseline.nodes])
    dp = search_min_backend_cost_cuts(dag, backend=backend)
    if dp["kind"] == "unknown":
        raise ValueError(f"{dag.name} cut search failed ({dp['reason']})")
    result = {
        "benchmark": name,
        "backend": backend,
        "maxDeg": dp["maxDeg"],
        "usedExactFpt": dp["usedExactFpt"],
        "maxFrontier": dp["maxFrontier"],
        "beforeCommittedCells": initial["committedCells"],
        "afterCommittedCells": dp["committedCells"],
        "beforeCost": price_metrics_for_backend(initial, backend),
        "afterCost": dp["backendCost"],
        "checkCutAssignPass": check_cut_assign(dag, dp["cutMask"], dp["maxDeg"], True),
        "cutIndices": [i for i, cut in enumerate(dp["cutMask"]) if cut],
    }
    if backend == DEFAULT_BACKEND:
        result.update(leanTheorem="Aurora.Rewrite.CutDp." + theorem,
                      beforeBinPcsCost=result["beforeCost"], afterBinPcsCost=result["afterCost"])
    return result


def run_benchmark_gf192(backend=DEFAULT_BACKEND):
    return _benchmark("gf192_mul", "gf192Mul_superopt_9_to_3_sound", build_gf192_mul_naive_dag(), backend)


def run_benchmark_gf192_chain(backend=DEFAULT_BACKEND):
    dag = build_gf192_chain_mul_naive_dag()
    result = _benchmark("gf192_chain_mul", "gf192ChainMul_interior_cut_18_to_6_sound", dag, backend)
    result["uncutDegree"] = sweep_metrics(dag, [False] * len(dag.nodes))["maxRawDeg"]
    result["outputOnlyFeasible"] = sweep_metrics(
        dag, [i in dag.outputs for i in range(len(dag.nodes))], max_deg=2
    )["ok"]
    result["interiorCuts"] = [i for i in result["cutIndices"] if i not in dag.outputs]
    return result


def run_benchmark_alu_loop(backend=DEFAULT_BACKEND):
    naive, folded = build_alu_mux_loop_dags()
    return _benchmark("alu_mux_loop", "aluMuxLoop_superopt_12_to_1_sound", folded, backend, naive)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Inspect Aurora FPT Cut-DP & turchin superoptimizer certificates."
    )
    parser.add_argument(
        "--benchmark",
        choices=["all", "gf192_mul", "gf192_chain_mul", "alu_mux_loop"],
        default="all",
        help="Benchmark suite to inspect (default: all).",
    )
    parser.add_argument("--backend", choices=BACKENDS, default=DEFAULT_BACKEND)
    parser.add_argument("--json", action="store_true", help="Emit JSON summary.")
    args = parser.parse_args()

    results: List[Dict[str, object]] = []
    if args.benchmark in ("all", "gf192_mul"):
        results.append(run_benchmark_gf192(args.backend))
    if args.benchmark in ("all", "gf192_chain_mul"):
        results.append(run_benchmark_gf192_chain(args.backend))
    if args.benchmark in ("all", "alu_mux_loop"):
        results.append(run_benchmark_alu_loop(args.backend))

    if args.json:
        print(json.dumps({"superoptResults": results}, indent=2))
        return 0

    print(f"Aurora bounded-frontier cut search for {args.backend} (w<=6)")
    print("-" * 78)
    for r in results:
        print(
            f"[{r['benchmark']}] cells: {r['beforeCommittedCells']} -> {r['afterCommittedCells']} | "
            f"cost: {r['beforeCost']} -> {r['afterCost']} | "
            f"FPT exact: {r['usedExactFpt']} (peak w={r['maxFrontier']}) | "
            f"checkCutAssign: {r['checkCutAssignPass']} | cuts={r['cutIndices']}"
        )
        if "leanTheorem" in r:
            print(f"    Lean cert: {r['leanTheorem']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
