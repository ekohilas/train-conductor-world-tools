"""Deterministic perturbed variants of an instance, for cross-checks and benchmarks.

The variants change `k`, drop a port or a city, and add or remove a few clouds. They are
generated from the base instance with a tiny linear congruential generator, so the same
variants come out on every Python version. Nothing here is used by any solver.

  python -m network_solver.variants data/instances/europe.json   # list them
"""
from __future__ import annotations

import dataclasses
import sys

from network_solver.distances import bfs, requirements
from network_solver.instance import Cell, Instance


class _Lcg:
    """Numerical Recipes LCG: tiny, deterministic and version-independent."""

    def __init__(self, seed: int) -> None:
        self.state = (seed * 2654435761 + 12345) % 2**32

    def below(self, n: int) -> int:
        self.state = (1664525 * self.state + 1013904223) % 2**32
        return (self.state >> 8) % n

    def sample(self, items: list, count: int) -> list:
        items = list(items)
        out = []
        for _ in range(min(count, len(items))):
            out.append(items.pop(self.below(len(items))))
        return out


def _valid(inst: Instance) -> bool:
    try:
        requirements(inst)
        return True
    except ValueError:
        return False


def _route_cells(inst: Instance) -> list[Cell]:
    """Free cells on at least one shortest path of a candidate pair, sorted."""
    cells = set()
    for port, req in requirements(inst).items():
        dist_p = bfs(inst, inst.ports[port])
        for city in req.candidates:
            dist_c = bfs(inst, inst.cities[city])
            for cell, dp in dist_p.items():
                if inst.is_free(cell) and dp + dist_c.get(cell, 10**9) == req.distance[city]:
                    cells.add(cell)
    return sorted(cells)


def with_k(inst: Instance, k: int) -> Instance:
    return dataclasses.replace(inst, k=k)


def without_port(inst: Instance, name: str) -> Instance:
    return dataclasses.replace(inst, ports={n: c for n, c in inst.ports.items() if n != name})


def without_city(inst: Instance, name: str) -> Instance:
    return dataclasses.replace(inst, cities={n: c for n, c in inst.cities.items() if n != name})


def add_clouds(inst: Instance, count: int, seed: int) -> Instance:
    """Blocks `count` free cells that currently lie on some shortest path, keeping the
    instance valid (every port still reaches k cities)."""
    rng = _Lcg(seed)
    blocked = set(inst.blocked)
    candidates = _route_cells(inst)
    added = 0
    while added < count and candidates:
        cell = candidates.pop(rng.below(len(candidates)))
        trial = dataclasses.replace(inst, blocked=frozenset(blocked | {cell}))
        if _valid(trial):
            blocked.add(cell)
            added += 1
    return dataclasses.replace(inst, blocked=frozenset(blocked))


def remove_clouds(inst: Instance, count: int, seed: int) -> Instance:
    """Unblocks `count` clouds that touch an open cell."""
    rng = _Lcg(seed)
    border = sorted(
        c for c in inst.blocked
        if any(n not in inst.blocked for n in inst.neighbours(c))
    )
    removed = set(rng.sample(border, count))
    return dataclasses.replace(inst, blocked=frozenset(inst.blocked - removed))


def europe_variants(inst: Instance) -> dict[str, Instance]:
    """Fourteen perturbed variants of the real map (or of any instance shaped like it)."""
    ports = sorted(inst.ports)
    cities = sorted(inst.cities)
    out = {
        "k7": with_k(inst, 7),
        "k8": with_k(inst, 8),
        "k10": with_k(inst, 10),
        "drop-port-" + ports[1]: without_port(inst, ports[1]),
        "drop-port-" + ports[3]: without_port(inst, ports[3]),
        "drop-city-" + cities[17]: without_city(inst, cities[17]),
        "drop-city-" + cities[19]: without_city(inst, cities[19]),
        "add-clouds-4": add_clouds(inst, 4, seed=1),
        "add-clouds-6": add_clouds(inst, 6, seed=2),
        "remove-clouds-6": remove_clouds(inst, 6, seed=3),
        "k8-add-clouds-4": add_clouds(with_k(inst, 8), 4, seed=4),
        "drop-city-" + cities[7] + "-remove-clouds-4":
            remove_clouds(without_city(inst, cities[7]), 4, seed=5),
        "k8-drop-port-" + ports[2]: without_port(with_k(inst, 8), ports[2]),
        "k7-remove-clouds-5": remove_clouds(with_k(inst, 7), 5, seed=6),
    }
    return {name: v for name, v in out.items() if _valid(v)}


def main(argv: list[str] | None = None) -> int:
    args = sys.argv[1:] if argv is None else argv
    base = Instance.load(args[0])
    for name, inst in europe_variants(base).items():
        reqs = requirements(inst)
        pairs = sum(len(r.candidates) for r in reqs.values())
        diff_b = len(inst.blocked ^ base.blocked)
        print(f"{name:40s} k={inst.k:2d} ports={len(inst.ports)} cities={len(inst.cities)} "
              f"candidate pairs={pairs} clouds changed={diff_b}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
