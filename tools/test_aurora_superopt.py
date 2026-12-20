"""Exercise bounded cut search, including the two three-node regressions."""

import itertools
import random
import unittest

if __package__:
    from . import aurora_superopt as opt
else:
    import aurora_superopt as opt


def graph(nodes, outputs):
    return opt.PolDag("regression", tuple(opt.PolNode(op, args, "pos") for op, args in nodes), outputs)


class CutSearchTests(unittest.TestCase):
    def test_forced_constant_output(self):
        dag = graph([("const", ()), ("input", ()), ("mul", (0, 1))], (0, 2))
        self.assertFalse(opt.check_cut_assign(dag, [True, False, True], 1, True))
        self.assertEqual(opt.search_min_backend_cost_cuts(dag, 1, 6, True),
                         {"kind": "unknown", "reason": "emptyFrontier"})
        forced = opt.search_min_backend_cost_cuts(dag, 2, 6, True)
        self.assertEqual(forced["cutMask"], [True, False, True])
        self.assertEqual(forced["maxFrontier"], 1)
        free = opt.search_min_backend_cost_cuts(dag, 1, 6, False)
        self.assertEqual(free["cutMask"], [False, False, False])
        self.assertEqual(free["maxFrontier"], 0)
        self.assertFalse(opt.check_cut_assign(dag, free["cutMask"], 1, True))

    def test_constant_cut_degree_zero(self):
        dag = graph([("const", ())], (0,))
        self.assertFalse(opt.check_cut_assign(dag, [True], 0, True))
        self.assertEqual(opt.search_min_backend_cost_cuts(dag, 0, 6, True),
                         {"kind": "unknown", "reason": "emptyFrontier"})
        self.assertEqual(opt.search_min_backend_cost_cuts(dag, 0, 6, False)["cutMask"], [False])

    def test_width_zero_never_leaks_invalid_mask(self):
        dag = graph([("input", ()), ("mul", (0, 0)), ("mul", (1, 1))], (2,))
        self.assertEqual(opt.sweep_metrics(dag, [False, False, True], 3)["maxRawDeg"], 4)
        self.assertFalse(opt.check_cut_assign(dag, [False, False, True], 3, True))
        self.assertEqual(opt.search_min_backend_cost_cuts(dag, 3, 0, True),
                         {"kind": "unknown", "reason": "widthExceeded"})
        result = opt.search_min_backend_cost_cuts(dag, 3, 1, True)
        self.assertEqual(result["cutMask"], [False, True, True])
        self.assertTrue(opt.check_cut_assign(dag, result["cutMask"], 3, True))

    def test_raw_degree_breaks_cell_tie(self):
        dag = opt.PolDag("price tie", (opt.PolNode("input", (0,), "neg"),
                         opt.PolNode("mul", (0, 0), "pos"), opt.PolNode("mul", (1, 1), "neg"),
                         opt.PolNode("mul", (2, 0), "pos")), (3,))
        result = opt.search_min_backend_cost_cuts(dag, 4, 6, True)
        self.assertEqual(result["cutMask"], [False, True, False, True])
        self.assertEqual(opt.price_metrics_for_backend(opt.sweep_metrics(dag, result["cutMask"])), 70)
        self.assertEqual(opt.price_metrics_for_backend(opt.sweep_metrics(dag, [False, False, True, True])), 76)

    def test_more_cells_can_reduce_price(self):
        dag = opt.PolDag("degree trade-off", (opt.PolNode("input", (0,), "neg"),
                         opt.PolNode("mul", (0, 0), "neg"), opt.PolNode("mul", (1, 1), "neg"),
                         opt.PolNode("mul", (2, 2), "pos"), opt.PolNode("mul", (3, 3), "neg"),
                         opt.PolNode("mul", (4, 0), "pos")), (5,))
        result = opt.search_min_backend_cost_cuts(dag, 17, 6, True)
        self.assertEqual(result["cutMask"], [False, False, True, False, False, True])
        self.assertEqual(opt.price_metrics_for_backend(opt.sweep_metrics(dag, result["cutMask"])), 84)
        self.assertEqual(opt.price_metrics_for_backend(opt.sweep_metrics(dag, [False] * 5 + [True])), 132)
        self.assertEqual(opt.price_metrics_for_backend(opt.sweep_metrics(dag, [n.pol == "pos" for n in dag.nodes])), 102)

    def test_uncut_over_degree_is_not_an_upper_bound(self):
        dag = opt.PolDag("uncut", (opt.PolNode("input", (0,), "neg"),
                         opt.PolNode("input", (1,), "neg"), opt.PolNode("mul", (0, 1), "neg"),
                         opt.PolNode("mul", (2, 2), "neg")), (3,))
        baseline = opt.sweep_metrics(dag, [False] * 4)
        self.assertEqual(baseline["maxRawDeg"], 4)
        result = opt.search_min_backend_cost_cuts(dag, 2)
        self.assertEqual(result["cutMask"], [False, False, True, True])
        self.assertGreater(result["backendCost"], opt.price_metrics_for_backend(baseline))

    def test_tensor_price_beats_cell_count(self):
        dag = graph([("input", (0,)), ("input", (1,)), ("mul", (0, 1)),
                     ("mul", (2, 2)), ("mul", (3, 3))], (4,))
        cheap_cells = opt.search_min_backend_cost_cuts(dag, 8, backend="clearWitness")
        self.assertEqual(cheap_cells["cutMask"], [False] * 4 + [True])
        self.assertEqual(opt.price_metrics_for_backend(
            opt.sweep_metrics(dag, cheap_cells["cutMask"]), "tensorZoda"), 101)
        result = opt.search_min_backend_cost_cuts(dag, 8, backend="tensorZoda")
        self.assertEqual(result["cutMask"], [False, False, True, True, True])
        self.assertEqual(result["backendCost"], 73)
        self.assertEqual(result["committedCells"], 3)

    def test_lattice_modes_and_rank(self):
        m = dict(wcet=7, committedCells=3, maxDegree=4)
        self.assertEqual(opt.price_metrics_for_backend(m, "akitaWhiteout", kappa=0,
                         hiding="whiteoutStatHiding"), 7 + 2 * (6 * 3 + 4 * 4) + 12)
        self.assertEqual(opt.price_metrics_for_backend(m, "coLatticeThresholdMpc", kappa=5,
                         hiding="mpcSecretShared"), 7 + 5 * (8 * 3 + 4 * 4) + 18)
        with self.assertRaises(ValueError):
            opt.price_metrics_for_backend(m, "unsupported")

    def test_scope_replayed(self):
        for dag in (graph([("mul", (0, 0))], (0,)), graph([("input", ())], (1,)),
                    graph([("const", (1,)), ("add", (-1, 0))], (1,)),
                    graph([("input", (-1,))], (0,)),
                    graph([("input", ()), ("mul", (0.5, 0))], (1,)),
                    graph([("input", ())], (True,))):
            with self.subTest(dag=dag):
                self.assertEqual(opt.search_min_backend_cost_cuts(dag),
                                 {"kind": "unknown", "reason": "replayFailed"})
        self.assertFalse(opt.check_cut_assign(graph([("const", ())], ()), [], 1, True))

    def test_deep_accumulator_traceback(self):
        n = 8192
        nodes = [("input", (0,))] + [("add", (i - 1, 0)) for i in range(1, n)]
        result = opt.search_min_backend_cost_cuts(graph(nodes, (n - 1,)), 1, 1, True, "tensorZoda")
        self.assertEqual(result["maxFrontier"], 1)
        self.assertEqual(result["cutMask"], [False] * (n - 1) + [True])
        self.assertEqual(result["backendCost"], n + 16 + 10)

    def test_small_dags_against_all_masks(self):
        rng = random.Random(27)
        for _ in range(100):
            n = rng.randrange(1, 8)
            nodes = [("const", ())]
            for i in range(1, n):
                op = rng.choice(["input", "const", "add", "sub", "mul", "scale", "mux"])
                u, v = rng.randrange(i), rng.randrange(i)
                args = {"input": (), "const": (), "scale": (u,), "mux": (0, u, v)}.get(op, (u, v))
                nodes.append((op, args))
            mixed = tuple(opt.PolNode(op, args, rng.choice(("pos", "neg"))) for op, args in nodes)
            for dag in (graph(nodes, (0, n - 1)), opt.PolDag("mixed", mixed, (0, n - 1))):
                masks = [(mask, opt.sweep_metrics(dag, list(mask)))
                         for mask in itertools.product((False, True), repeat=n)]
                for force, cap in itertools.product((False, True), (0, 1, 2, 3, 8, 17)):
                    feasible = [m for mask, m in masks if m["maxRawDeg"] <= cap
                                and (cap >= 1 or not any(mask))
                                and (not force or all(mask[i] for i in dag.outputs))]
                    for backend in opt.BACKENDS:
                        with self.subTest(dag=dag, cap=cap, force=force, backend=backend):
                            result = opt.search_min_backend_cost_cuts(dag, cap, n, force, backend)
                            if not feasible:
                                self.assertEqual(result, {"kind": "unknown", "reason": "emptyFrontier"})
                                continue
                            self.assertEqual(result["kind"], "verifiedCandidate")
                            self.assertTrue(opt.check_cut_assign(dag, result["cutMask"], cap, force))
                            m = opt.sweep_metrics(dag, result["cutMask"])
                            self.assertEqual((result["backendCost"], result["committedCells"], m["maxRawDeg"]),
                                             min((opt.price_metrics_for_backend(v, backend),
                                                  v["committedCells"], v["maxRawDeg"]) for v in feasible))

    def test_loop_preserves_both_branches(self):
        def evaluate(dag, x, guard):
            tape = []
            for node in dag.nodes:
                a = node.args
                if node.op == "input":
                    tape.append(x)
                elif node.op == "const":
                    tape.append(a[0])
                elif node.op == "mux":
                    tape.append(tape[a[1] if guard else a[2]])
                else:
                    self.assertEqual(node.op, "add")
                    tape.append(tape[a[0]] + tape[a[1]])
            return tape[dag.outputs[0]]

        for x, delta, bad, guard in itertools.product((0, -3, 42), (7, -1), (99, 0), (False, True)):
            for dag in opt.build_alu_mux_loop_dags(delta, bad):
                self.assertEqual(evaluate(dag, x, guard), x + 4 * (delta if guard else bad))

    def test_benchmark_cuts(self):
        for run, expected in ((opt.run_benchmark_gf192, [11, 17, 23]),
                              (opt.run_benchmark_gf192_chain, [14, 20, 26, 31, 38, 44]),
                              (opt.run_benchmark_alu_loop, [4])):
            result = run()
            self.assertTrue(result["checkCutAssignPass"])
            self.assertEqual(result["cutIndices"], expected)


if __name__ == "__main__":
    unittest.main()
