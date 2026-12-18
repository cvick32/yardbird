from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from main import choose_baseline_strategy
from src.benchmark_parsing import BenchmarkParser, group_benchmark_results


class BenchmarkParserTests(unittest.TestCase):
    def test_nested_toy_examples_is_not_a_config_prefix(self):
        parser = BenchmarkParser([])
        name = "examples/quantified-transition-systems/generated-vmt/mypyvy/examples/fbii/toy_examples/dealer_proph.pyv.vmt"
        self.assertEqual(parser._extract_clean_example_name(name), name)
        self.assertEqual(parser._extract_clean_example_name("deep_" + name), name)

    def test_native_solver_counts_quantifiers_and_array_lemmas(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)
        for strategy in ("concrete", "abstract-with-quantifiers"):
            entry = {
                "strategy": strategy,
                "cost_function": "bmc-cost",
                "result": {
                    "Success": {
                        "solver_statistics": {
                            "stats": {
                                "quant instantiations": 12580032,
                                "array ext ax": 18739,
                                "array ax1": 2,
                                "total.array ax1": 5,
                                "array ax2": 3,
                                "abstract.array ax1": 5,
                            }
                        }
                    }
                },
            }
            parsed = parser._parse_single_result("client_server.vmt", entry)
            self.assertEqual(parsed.used_instantiations, 12580032 + 18739 + 5 + 3)

    def test_countermodel_ablation_settings_remain_distinct(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)
        base = {
            "strategy": "abstract",
            "cost_function": "bmc-cost",
            "policy": "countermodel-guided",
            "guidance_schedule": "immediate",
            "guidance_work": 4096,
            "guidance_transition_order": "predecessor-first",
            "guidance_action_requirements": "when-unproductive",
            "prefer_axioms": False,
            "result": {"Timeout": 500000},
        }
        variants = [
            {},
            {"theory": "array"},
            {"theory": "quantifiers"},
            {"guidance_work": 1024},
            {"guidance_transition_order": "current-first"},
            {"guidance_action_requirements": "always"},
            {"prefer_axioms": True},
        ]
        results = [
            parser._parse_single_result("bakery.vmt", {**base, **v}) for v in variants
        ]
        _, keys = group_benchmark_results(results)
        self.assertEqual(len(keys), len(variants))
        self.assertEqual(len({r.get_display_name() for r in results}), len(variants))
        for result, variant in zip(results, variants):
            self.assertEqual(
                result.get_configuration()["theory"], variant.get("theory", "auto")
            )
            for key in (
                "guidance_work",
                "guidance_transition_order",
                "guidance_action_requirements",
                "prefer_axioms",
            ):
                self.assertEqual(
                    result.get_configuration()[key], variant.get(key, base[key])
                )

    def test_reasoning_sweep_configurations_remain_distinct(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)
        results = [
            parser._parse_single_result(
                "a.vmt",
                {
                    "strategy": "abstract",
                    "cost_function": "bmc-cost",
                    "policy": "llm-one-shot",
                    "no_guided_fallback": True,
                    "llm": {
                        "llm_provider": "openai",
                        "llm_model": model,
                        "llm_reasoning_effort": effort,
                        "llm_max_output_tokens": 32768,
                    },
                    "result": {"Timeout": 120000},
                },
            )
            for model, effort in [
                ("gpt-6-astra", "low"),
                ("gpt-6-astra", "high"),
                ("gpt-6-astra", "max"),
                ("gpt-6-luna", "low"),
                ("gpt-6-luna", "medium"),
                ("gpt-6-luna", "high"),
            ]
        ]
        _, keys = group_benchmark_results(results)
        self.assertEqual(len(keys), 6)
        self.assertEqual(len({r.get_display_name() for r in results}), 6)
        self.assertEqual(
            results[0].get_configuration()["llm"]["llm_reasoning_effort"], "low"
        )

    def test_guided_identity_uses_behavior_not_log_paths_or_pricing(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)

        def parse(policy, section, settings):
            return parser._parse_single_result(
                "a.vmt",
                {
                    "strategy": "abstract",
                    "cost_function": "bmc-cost",
                    "policy": policy,
                    section: settings,
                    "result": {"Timeout": 120000},
                },
            )

        for policy, section, field, first, second in [
            ("llm-one-shot", "llm", "llm_max_output_tokens", 4096, 32768),
            ("llm", "llm", "llm_max_calls", 10, 20),
            ("symbolic-llm", "llm", "symbolic_operations", 2, 8),
            ("conditional-binding", "decision_model", "jev_attempts", 1, 5),
            ("random-instantiation", "random", "random_samples", 1, 1000),
            ("random-instantiation", "random", "random_seed", 0, 1),
        ]:
            with self.subTest(field=field):
                a = parse(policy, section, {field: first})
                b = parse(policy, section, {field: second})
                self.assertNotEqual(a.get_strategy_id(), b.get_strategy_id())
        a = parse("llm-one-shot", "llm", {"llm_model": "model", "llm_log": "a.jsonl"})
        b = parse(
            "llm-one-shot",
            "llm",
            {"llm_model": "model", "llm_log": "b.jsonl", "pricing": {"rate": 1}},
        )
        self.assertEqual(a.get_strategy_id(), b.get_strategy_id())
        with self.assertRaisesRegex(ValueError, "Duplicate benchmark/configuration"):
            group_benchmark_results([a, b])

    def test_strict_and_fallback_jev_remain_distinct_in_legacy_figures(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)
        results = [
            parser._parse_single_result(
                "a.vmt",
                {
                    "strategy": "abstract",
                    "cost_function": "bmc-cost",
                    "policy": "one-shot",
                    "no_guided_fallback": strict,
                    "result": {"Timeout": 1000},
                },
            )
            for strict in (True, False)
        ]
        self.assertNotEqual(results[0].get_strategy_id(), results[1].get_strategy_id())
        self.assertNotEqual(
            results[0].get_display_name(), results[1].get_display_name()
        )

    def test_named_policies_and_guidance_schedules_remain_separate(self) -> None:
        parser = BenchmarkParser.__new__(BenchmarkParser)
        results = [
            parser._parse_single_result(
                "examples/protocol.vmt",
                {
                    "strategy": "abstract",
                    "cost_function": "bmc-cost",
                    "policy": policy,
                    "guidance_schedule": schedule,
                    "candidate_winners_per_group": 20,
                    "depth": 20,
                    "result": {"Timeout": 500000},
                },
            )
            for policy, schedule in [
                (None, None),
                ("german-fast", None),
                ("countermodel-guided", "immediate"),
                ("countermodel-guided", "supplement"),
            ]
        ]
        grouped, strategy_ids = group_benchmark_results(results)
        self.assertEqual(len(grouped), 1)
        self.assertEqual(len(strategy_ids), 4)
        self.assertEqual(len({r.get_display_name() for r in results}), 4)
        self.assertEqual(
            results[3].get_configuration()["policy"], "countermodel-guided"
        )
        self.assertEqual(
            results[3].get_configuration()["guidance_schedule"], "supplement"
        )
        self.assertIn("supplement", results[3].get_display_name())

    def test_found_proof_is_a_solved_result(self) -> None:
        payload = {
            "benchmarks": [
                {
                    "example": "deep_examples/array/proof.vmt",
                    "result": [
                        {
                            "strategy": "abstract",
                            "cost_function": "bmc-cost",
                            "egraph_builder": "cone-then-full",
                            "run_time": 250,
                            "depth": 5,
                            "result": {
                                "_FoundProof": {
                                    "total_instantiations_added": 7,
                                    "solver_statistics": {
                                        "stats": {
                                            "num checks": 3,
                                            "solver_time": 0.1,
                                            "total_solver_time": 0.2,
                                            "conflicts": 11,
                                            "total.conflicts": 14,
                                            "decisions": 23,
                                            "abstract.decisions": 23,
                                            "total.decisions": 27,
                                        }
                                    },
                                }
                            },
                        }
                    ],
                }
            ]
        }
        with tempfile.TemporaryDirectory() as temp_dir:
            path = Path(temp_dir) / "result.json"
            path.write_text(json.dumps(payload))
            parsed = BenchmarkParser([path]).all_results[0]

        self.assertTrue(parsed.success)
        self.assertEqual(parsed.result_type, "_FoundProof")
        self.assertEqual(parsed.used_instantiations, 7)
        self.assertEqual(parsed.num_checks, 3)
        self.assertEqual(parsed.total_conflicts, 14)
        self.assertEqual(parsed.solver_time_s, 0.2)
        self.assertEqual(parsed.solver_stats["decisions"], 27)
        self.assertEqual(parsed.solver_stats["abstract.decisions"], 23)
        self.assertEqual(parsed.get_strategy_id(), "abstract_bmc-cost_cone-then-full")
        self.assertEqual(parsed.get_display_name(), "BMC Cost + Cone Then Full")

    def test_extended_ablation_policy_has_unique_identity_and_label(self) -> None:
        def entry(property_mode: str, ranker: str = "prefer-source") -> dict:
            return {
                "strategy": "abstract",
                "solver": "z3",
                "cost_function": "bmc-cost",
                "egraph_builder": "full",
                "instantiation_ranker": ranker,
                "candidate_winners_per_group": 4,
                "property_check_mode": property_mode,
                "instantiation_strategy": "full-unroll",
                "preprocess_exact_read_after_write": False,
                "run_time": 100,
                "depth": 50,
                "result": {
                    "Success": {
                        "total_instantiations_added": 2,
                        "solver_statistics": {
                            "stats": {"num checks": 3, "solver_time": 0.1}
                        },
                    }
                },
            }

        payload = {
            "metadata": {"total_benchmarks": 2},
            "benchmarks": [
                {"example": "examples/array/a.vmt", "result": [entry("scoped")]},
                {
                    "example": "examples/array/a.vmt",
                    "result": [entry("assumptions")],
                },
            ],
        }
        with tempfile.TemporaryDirectory() as temp_dir:
            path = Path(temp_dir) / "result.json"
            path.write_text(json.dumps(payload))
            results = BenchmarkParser([path]).all_results

        grouped, strategy_ids = group_benchmark_results(results)
        self.assertEqual(len(grouped), 1)
        self.assertEqual(len(strategy_ids), 2)
        self.assertNotEqual(results[0].get_strategy_id(), results[1].get_strategy_id())
        self.assertIn("N=4", results[0].get_display_name())
        self.assertIn("assuming", results[1].get_display_name())
        self.assertNotEqual(results[0].get_plot_style(), results[1].get_plot_style())

    def test_preexisting_term_cost_policy_is_the_ablation_baseline(self) -> None:
        result = BenchmarkParser.__new__(BenchmarkParser)._parse_single_result(
            "examples/array/a.vmt",
            {
                "strategy": "abstract",
                "solver": "z3",
                "cost_function": "bmc-cost",
                "egraph_builder": "full",
                "instantiation_ranker": "term-cost",
                "candidate_winners_per_group": 1,
                "property_check_mode": "scoped",
                "instantiation_strategy": "full-unroll",
                "preprocess_exact_read_after_write": False,
                "depth": 50,
                "result": {"Timeout": {}},
            },
        )
        baseline_id = result.get_strategy_id()
        self.assertEqual(choose_baseline_strategy({baseline_id, "other"}), baseline_id)

    def test_quantified_axiom_series_identify_the_solver(self):
        parser = BenchmarkParser.__new__(BenchmarkParser)
        entry = {"strategy": "abstract-with-quantifiers", "result": {"Timeout": {}}}
        cvc5 = parser._parse_single_result("a.vmt", {**entry, "solver": "cvc5"})
        z3 = parser._parse_single_result("a.vmt", {**entry, "solver": "z3"})
        self.assertEqual(cvc5.get_display_name(), "CVC5 Quantified Axioms")
        self.assertNotEqual(cvc5.get_strategy_id(), z3.get_strategy_id())

    def test_recurrent_product_flag_has_distinct_identity_and_label(self) -> None:
        def entry(enabled: bool) -> dict:
            return {
                "strategy": "abstract",
                "solver": "z3",
                "cost_function": "bmc-cost",
                "egraph_builder": "source-then-full",
                "instantiation_ranker": "prefer-source",
                "candidate_winners_per_group": 16,
                "property_check_mode": "assumptions",
                "instantiation_strategy": "full-unroll",
                "preprocess_exact_read_after_write": False,
                "abstract_recurrent_products": enabled,
                "run_time": 100,
                "depth": 50,
                "result": {"Timeout": {}},
            }

        parser = BenchmarkParser.__new__(BenchmarkParser)
        enabled = parser._parse_single_result("examples/array/a.vmt", entry(True))
        disabled = parser._parse_single_result("examples/array/a.vmt", entry(False))

        self.assertNotEqual(enabled.get_strategy_id(), disabled.get_strategy_id())
        self.assertIn("recurrent products", enabled.get_display_name())

    def test_guarded_read_updates_flag_has_distinct_identity_and_label(self) -> None:
        def entry(enabled: bool) -> dict:
            return {
                "strategy": "abstract",
                "solver": "z3",
                "cost_function": "bmc-cost",
                "egraph_builder": "source-then-full",
                "instantiation_ranker": "prefer-source",
                "candidate_winners_per_group": 16,
                "property_check_mode": "assumptions",
                "instantiation_strategy": "full-unroll",
                "preprocess_exact_read_after_write": False,
                "guarded_read_updates": enabled,
                "run_time": 100,
                "depth": 50,
                "result": {"Timeout": {}},
            }

        parser = BenchmarkParser.__new__(BenchmarkParser)
        enabled = parser._parse_single_result("examples/array/a.vmt", entry(True))
        disabled = parser._parse_single_result("examples/array/a.vmt", entry(False))

        self.assertNotEqual(enabled.get_strategy_id(), disabled.get_strategy_id())
        self.assertIn("guarded read updates", enabled.get_display_name())

    def test_auxiliary_synthesis_has_distinct_identity_and_label(self) -> None:
        def entry(trigger: str, guard_policy: str) -> dict:
            return {
                "strategy": "abstract",
                "solver": "z3",
                "cost_function": "bmc-cost",
                "egraph_builder": "source-then-full",
                "instantiation_ranker": "prefer-source",
                "candidate_winners_per_group": 16,
                "property_check_mode": "assumptions",
                "instantiation_strategy": "full-unroll",
                "preprocess_exact_read_after_write": False,
                "abstract_recurrent_products": False,
                "auxiliary_synthesis": {
                    "trigger": trigger,
                    "guard_policy": guard_policy,
                    "manual_after": None,
                    "refinement_limit_window": None,
                    "repeated_pattern_threshold": None,
                },
                "run_time": 100,
                "depth": 50,
                "result": {"Timeout": {}},
            }

        parser = BenchmarkParser.__new__(BenchmarkParser)
        baseline = parser._parse_single_result(
            "examples/array/a.vmt", entry("off", "true")
        )
        auxiliary = parser._parse_single_result(
            "examples/array/a.vmt", entry("non-local", "interpolant")
        )

        self.assertNotEqual(baseline.get_strategy_id(), auxiliary.get_strategy_id())
        self.assertIn("aux non local", auxiliary.get_display_name())
        self.assertIn("interpolant guard", auxiliary.get_display_name())


if __name__ == "__main__":
    unittest.main()
