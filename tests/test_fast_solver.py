"""Tests for the fast exact solver (network_solver/fast.py).

Correctness evidence:
  * agreement with the CP-SAT baseline (`network_solver.cpsat.solve`) on 312 random
    instances of mixed sizes up to 10x10, with blocked cells, ties, infeasible instances
    and positive excess (`test_matches_cpsat_on_random_instances`), and a check that the
    sample really contains all of those (`test_random_sample_covers_the_hard_cases`);
  * agreement with an edge-subset brute force on tiny grids, which shares no modelling
    with either solver;
  * hand-made instances for each branch of the algorithm.
Perturbed variants of the real map are in tests/test_fast_variants.py.
"""
from __future__ import annotations

import collections
import warnings

import pytest

from network_solver import cpsat, fast, verify
from network_solver.distances import requirements
from network_solver.generate import random_instance
from network_solver.instance import Instance

from test_network_solver import brute_force

# (width, height, ports, cities, k, blocked_fraction). Crowded shapes give positive
# excess, infeasible instances and the general fallback; sparse ones give excess 0.
SHAPES = [
    (3, 3, 2, 3, 2, 0.15), (4, 4, 2, 3, 2, 0.1), (4, 4, 3, 4, 3, 0.2), (5, 4, 2, 4, 3, 0.1),
    (5, 5, 3, 4, 2, 0.15), (5, 5, 4, 5, 4, 0.25), (6, 5, 3, 5, 3, 0.1), (6, 6, 3, 5, 2, 0.2),
    (6, 6, 5, 6, 4, 0.3), (7, 6, 3, 6, 3, 0.15), (7, 7, 4, 6, 3, 0.1), (3, 5, 3, 4, 3, 0.1),
    (8, 6, 4, 6, 4, 0.2), (8, 8, 4, 7, 3, 0.15), (9, 7, 3, 8, 4, 0.1), (10, 8, 4, 8, 3, 0.2),
    (10, 10, 4, 8, 4, 0.15), (10, 10, 5, 9, 3, 0.25), (5, 5, 2, 6, 4, 0.0), (6, 6, 4, 4, 4, 0.05),
    (4, 6, 3, 5, 2, 0.3), (9, 9, 6, 6, 2, 0.1), (10, 10, 3, 5, 5, 0.3), (10, 10, 6, 10, 2, 0.05),
]
ROUNDS = 13  # 24 shapes x 13 seeds = 312 instances


def _config(shape_index: int, round_index: int) -> dict:
    w, h, p, c, k, b = SHAPES[shape_index]
    return dict(width=w, height=h, ports=p, cities=c, k=k, blocked_fraction=b,
                seed=1000 * round_index + shape_index)


_cache: dict[tuple[int, int], dict] = {}


def _compare(shape_index: int, round_index: int) -> dict:
    """Solves one random instance with both solvers and records what happened."""
    key = (shape_index, round_index)
    if key in _cache:
        return _cache[key]
    config = _config(shape_index, round_index)
    inst = random_instance(**config)
    reqs = requirements(inst)
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        fast_sol, fast_stats = fast.solve(inst, time_limit=300)
        base_sol, base_stats = cpsat.solve(inst, time_limit=300)
    record = {
        "config": config,
        "ties": any(r.choose < len(r.tied) for r in reqs.values()),
        "blocked": len(inst.blocked),
        "size": inst.width * inst.height,
        "steps": [s["step"] for s in fast_stats["steps"]],
        "problem": None,
    }
    if base_sol is None:
        assert base_stats["status"] == "INFEASIBLE", (config, base_stats)
        record["cost"] = None
        if fast_sol is not None or fast_stats["status"] != "INFEASIBLE":
            record["problem"] = f"baseline infeasible, fast says {fast_stats}"
    else:
        assert base_stats["optimal"], (config, base_stats)
        expected = verify.check(inst, base_sol).cost
        record["cost"] = expected
        if fast_sol is None or not fast_stats["optimal"]:
            record["problem"] = f"baseline {expected}, fast says {fast_stats}"
        else:
            report = verify.check(inst, fast_sol)
            reported = (fast_stats["excess"], fast_stats["tiles"])
            if not report.ok or report.cost != expected or reported != expected:
                record["problem"] = (f"baseline {expected}, fast verified {report.cost} "
                                     f"reported {reported} errors {report.errors}")
    _cache[key] = record
    return record


@pytest.mark.parametrize("round_index", range(ROUNDS))
def test_matches_cpsat_on_random_instances(round_index):
    problems = []
    for shape_index in range(len(SHAPES)):
        record = _compare(shape_index, round_index)
        if record["problem"]:
            problems.append((record["config"], record["problem"]))
    assert not problems, problems


def test_random_sample_covers_the_hard_cases():
    records = [_compare(s, r) for r in range(ROUNDS) for s in range(len(SHAPES))]
    assert len(records) >= 300
    assert not [r for r in records if r["problem"]]
    count = collections.Counter()
    for r in records:
        count["infeasible"] += r["cost"] is None
        count["excess0"] += r["cost"] is not None and r["cost"][0] == 0
        count["excess2"] += r["cost"] is not None and r["cost"][0] == 2
        count["excess4+"] += r["cost"] is not None and r["cost"][0] >= 4
        count["ties"] += r["ties"]
        count["blocked"] += r["blocked"] > 0
        count["10x10"] += r["size"] == 100
        count["small"] += r["size"] <= 25
        count["several-rounds"] += r["steps"].count("release") > 1
        count["one-round"] += r["steps"].count("release") == 1
    print(dict(count))
    assert count["infeasible"] >= 5, count
    assert count["excess0"] >= 100, count
    assert count["excess2"] >= 30, count
    assert count["excess4+"] >= 20, count
    assert count["ties"] >= 100, count
    assert count["blocked"] >= 200, count
    assert count["10x10"] >= 40 and count["small"] >= 60, count
    # every branch of the algorithm is exercised
    assert count["several-rounds"] >= 10 and count["one-round"] >= 30, count


@pytest.mark.parametrize("seed", range(12))
def test_matches_brute_force(seed):
    inst = random_instance(width=3, height=3, ports=2, cities=3, k=2,
                           blocked_fraction=0.15, seed=seed)
    expected = brute_force(inst)
    sol, stats = fast.solve(inst, time_limit=60)
    if expected is None:
        assert sol is None and stats["status"] == "INFEASIBLE"
        return
    assert stats["optimal"], stats
    report = verify.check(inst, sol)
    assert report.ok, report.errors
    assert report.cost == expected == (stats["excess"], stats["tiles"])


def test_crossing_forces_excess():
    # Two straight unique shortest paths cross at (2, 2); one pair must jog by 2.
    inst = Instance(width=5, height=5, blocked=frozenset(), k=2,
                    ports={"P1": (0, 2), "P2": (2, 0)}, cities={"C1": (4, 2), "C2": (2, 4)})
    sol, stats = fast.solve(inst, time_limit=60)
    assert stats["optimal"] and stats["excess"] == 2, stats
    assert [s["step"] for s in stats["steps"]] == ["pinned", "release", "gated"]
    base, _ = cpsat.solve(inst, time_limit=60)
    assert verify.check(inst, sol).cost == verify.check(inst, base).cost


def test_degree_rule_makes_instance_infeasible():
    # A plus: the port must reach all three cities through the centre cell, which would
    # need four connections. Distances are finite, yet no network exists.
    blocked = frozenset((x, y) for x in range(3) for y in range(3)
                        if (x, y) not in {(1, 0), (0, 1), (1, 1), (2, 1), (1, 2)})
    inst = Instance(width=3, height=3, blocked=blocked, k=3,
                    ports={"P": (1, 0)}, cities={"A": (0, 1), "B": (2, 1), "C": (1, 2)})
    sol, stats = fast.solve(inst, time_limit=60)
    assert sol is None and stats["status"] == "INFEASIBLE"
    assert stats["steps"][-1]["step"] == "feasibility"
    assert stats["steps"][-1]["feasible"] is False
    base, base_stats = cpsat.solve(inst, time_limit=60)
    assert base is None and base_stats["status"] == "INFEASIBLE"


def test_unreachable_city_is_infeasible():
    # C2 is reachable only through C1, so the port cannot reach k = 2 cities.
    inst = Instance(width=4, height=1, blocked=frozenset(), k=2,
                    ports={"P": (0, 0)}, cities={"C1": (2, 0), "C2": (3, 0)})
    sol, stats = fast.solve(inst)
    assert sol is None and stats["status"] == "INFEASIBLE"


def test_port_next_to_city_uses_direct_edge():
    inst = Instance(width=2, height=2, blocked=frozenset(), k=1,
                    ports={"P": (0, 0)}, cities={"C": (1, 0)})
    sol, stats = fast.solve(inst, time_limit=60)
    assert stats["optimal"] and (stats["excess"], stats["tiles"]) == (0, 0)
    assert verify.check(inst, sol).cost == (0, 0)


def test_long_detour_uses_general_fallback():
    # A plus around the centre (2, 2): the port reaches A, B and C at distance 2 only
    # through the centre, which would need four connections. The only other route is a
    # ring road from the port round to C, 10 steps longer. So one pair is released
    # (r = 1) but the optimal excess is 10, not 2, and the general fallback must run.
    free = {(2, 2), (2, 0), (3, 0), (4, 0), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4),
            (4, 4), (3, 4), (2, 4)}
    terminals = {"P": (2, 1), "A": (1, 2), "B": (3, 2), "C": (2, 3)}
    blocked = frozenset((x, y) for x in range(6) for y in range(5)
                        if (x, y) not in free and (x, y) not in terminals.values())
    inst = Instance(width=6, height=5, blocked=blocked, k=3, ports={"P": terminals["P"]},
                    cities={n: terminals[n] for n in "ABC"})
    sol, stats = fast.solve(inst, time_limit=60)
    assert stats["optimal"] and (stats["excess"], stats["tiles"]) == (10, 12), stats
    assert verify.check(inst, sol).cost == (10, 12)
    steps = [s["step"] for s in stats["steps"]]
    assert steps[:4] == ["pinned", "release", "gated", "feasibility"], steps
    assert steps.count("release") > 1  # the caps were raised more than once
    base, base_stats = cpsat.solve(inst, time_limit=60)
    assert base_stats["optimal"] and verify.check(inst, base).cost == (10, 12)


def test_time_limit_reports_unknown():
    inst = random_instance(width=10, height=10, ports=5, cities=9, k=3,
                           blocked_fraction=0.25, seed=5)
    sol, stats = fast.solve(inst, time_limit=0.0)
    assert sol is None or stats["optimal"]
    assert stats["status"] in ("UNKNOWN", "OPTIMAL")
