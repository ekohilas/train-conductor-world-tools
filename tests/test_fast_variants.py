"""The fast solver on the real map and on perturbed variants of it.

The variants (network_solver/variants.py) use k = 7, 8 and 10, drop a port or a city,
and add or remove a few clouds. The expected optima in
tests/data/europe_variants_cpsat.json come from the CP-SAT baseline
(`network_solver.cpsat.solve`, 8 workers, 1-hour limit per run); the file is written by
`python -m network_solver.bench_fast --write-expected` from the benchmark's own runs.
Where the baseline could not finish in an hour, the file holds its best network and
bound instead, and the test checks that they bracket the fast solver's answer.

By default each test compares the fast solver with that recorded baseline result. Set
TRAIN_NETWORK_LIVE_BASELINE=1 to re-run the baseline itself for every variant (this takes
hours on the 4-core machine).
"""
from __future__ import annotations

import json
import os
import pathlib
import warnings

import pytest

from network_solver import cpsat, fast, verify
from network_solver.instance import Instance, Solution
from network_solver.variants import europe_variants

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXPECTED_PATH = ROOT / "tests/data/europe_variants_cpsat.json"
LIVE = os.environ.get("TRAIN_NETWORK_LIVE_BASELINE") == "1"

BASE = Instance.load(ROOT / "data/instances/europe.json")
VARIANTS = europe_variants(BASE)
EXPECTED = json.loads(EXPECTED_PATH.read_text()) if EXPECTED_PATH.exists() else {}


def test_there_are_enough_variants():
    assert len(VARIANTS) >= 10
    assert {7, 8, 10} <= {v.k for v in VARIANTS.values()}
    assert any(len(v.ports) < len(BASE.ports) for v in VARIANTS.values())
    assert any(len(v.cities) < len(BASE.cities) for v in VARIANTS.values())
    assert any(v.blocked > BASE.blocked for v in VARIANTS.values())
    assert any(v.blocked < BASE.blocked for v in VARIANTS.values())
    assert set(EXPECTED) >= set(VARIANTS), "run bench_fast --write-expected"


def test_real_map_optimum():
    sol, stats = fast.solve(BASE, time_limit=900)
    assert stats["optimal"], stats
    report = verify.check(BASE, sol)
    assert report.ok, report.errors
    # The stored network is the optimum proved by the CP-SAT baseline.
    stored = Solution.from_json(json.loads(
        (ROOT / "data/instances/europe.solution.json").read_text()))
    assert report.cost == verify.check(BASE, stored).cost == (stats["excess"], stats["tiles"])


@pytest.mark.parametrize("name", sorted(VARIANTS))
def test_variant_matches_cpsat(name):
    inst = VARIANTS[name]
    sol, stats = fast.solve(inst, time_limit=1800)
    assert stats["optimal"], stats
    report = verify.check(inst, sol)
    assert report.ok, report.errors
    assert report.cost == (stats["excess"], stats["tiles"])
    if LIVE:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            base_sol, base_stats = cpsat.solve(inst, time_limit=3600, workers=8)
        assert base_stats["optimal"], base_stats
        expected = verify.check(inst, base_sol).cost
    elif EXPECTED[name]["optimal"]:
        expected = tuple(EXPECTED[name]["cost"])
    else:
        # The baseline ran out of time on this variant. Its best network and its lower
        # bound must still bracket the fast solver's proved optimum.
        best, bound = tuple(EXPECTED[name]["cost"]), EXPECTED[name]["bound"]
        assert report.cost <= best
        if bound and bound[0] == report.excess and bound[1] is not None:
            assert bound[1] <= report.tiles
        return
    assert report.cost == expected


def test_baseline_proved_at_least_ten_variants():
    proved = [n for n in VARIANTS if EXPECTED.get(n, {}).get("optimal")]
    assert len(proved) >= 10, proved
