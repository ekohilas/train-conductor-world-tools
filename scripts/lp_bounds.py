"""LP bounds of several formulations of the tile model (experiment record).

    pip install highspy
    python scripts/lp_bounds.py [instance.json]

Not part of the solver. It reproduces the LP numbers quoted in docs/fast-solver.md: the
LP relaxation of "minimise tiles" with per-pair flows in level graphs, for the detour
pairs the fast solver finds, with optional strengthening:

    pairin   tile >= inflow of each pair at the cell
    port     the routes of one port enter a cell through one arc (tile >= that inflow)
    city     the routes into one city leave a cell through one arc
    deg3z    sum of the edges at a crossroads <= 3 * tile

The detour pairs are taken from the fast solver's own release step, so the script works
on any instance whose optimal excess is found in the first round.
"""
from __future__ import annotations

import collections
import pathlib
import sys
import time

import highspy
import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))

from network_solver import fast  # noqa: E402
from network_solver.distances import requirements  # noqa: E402
from network_solver.instance import Instance  # noqa: E402


class Lp:
    """A tiny row-wise LP builder for HiGHS. All variables live in [lb, 1]."""

    def __init__(self) -> None:
        self.lb, self.cost = [], []
        self.starts, self.index, self.value = [0], [], []
        self.row_lb, self.row_ub = [], []

    def var(self, lb: float = 0.0, cost: float = 0.0) -> int:
        self.lb.append(lb)
        self.cost.append(cost)
        return len(self.lb) - 1

    def row(self, terms: list[tuple[int, float]], lb: float | None, ub: float | None) -> None:
        self.index.extend(i for i, _ in terms)
        self.value.extend(v for _, v in terms)
        self.starts.append(len(self.index))
        self.row_lb.append(-highspy.kHighsInf if lb is None else lb)
        self.row_ub.append(highspy.kHighsInf if ub is None else ub)

    def solve(self) -> float | None:
        lp = highspy.HighsLp()
        lp.num_col_, lp.num_row_ = len(self.lb), len(self.row_lb)
        lp.col_cost_ = np.array(self.cost, dtype=float)
        lp.col_lower_ = np.array(self.lb, dtype=float)
        lp.col_upper_ = np.ones(len(self.lb))
        lp.row_lower_ = np.array(self.row_lb, dtype=float)
        lp.row_upper_ = np.array(self.row_ub, dtype=float)
        lp.a_matrix_.format_ = highspy.MatrixFormat.kRowwise
        lp.a_matrix_.start_ = np.array(self.starts, dtype=np.int32)
        lp.a_matrix_.index_ = np.array(self.index, dtype=np.int32)
        lp.a_matrix_.value_ = np.array(self.value, dtype=float)
        solver = highspy.Highs()
        solver.setOptionValue("output_flag", False)
        solver.passModel(lp)
        solver.run()
        if solver.getModelStatus() != highspy.HighsModelStatus.kOptimal:
            return None
        return solver.getInfo().objective_function_value


def tile_lp(geo: fast._Geometry, caps: dict[int, int], max_excess: int, opts: set[str],
            degree: bool = True) -> Lp:
    lp = Lp()
    tile: dict = {}
    edge: dict = {}

    def z(v):
        if v not in tile:
            tile[v] = lp.var(cost=1.0)
        return tile[v]

    def y(u, v):
        key = frozenset((u, v))
        if key not in edge:
            edge[key] = lp.var()
        return edge[key]

    excess = []
    city_arcs: dict = collections.defaultdict(lambda: collections.defaultdict(list))
    for port, group in geo.by_port.items():
        port_arcs = collections.defaultdict(list)
        tied = []
        for pair in group:
            s = lp.var(lb=1.0 if pair.required else 0.0)
            if not pair.required:
                tied.append(s)
            inflow, outflow = collections.defaultdict(list), collections.defaultdict(list)
            cell_in = collections.defaultdict(list)
            source, sink = [], []
            for (u, lu, v, lv) in geo.level_arcs(pair, caps.get(pair.index, 0)):
                f = lp.var()
                lp.row([(f, 1.0), (y(u, v), -1.0)], None, 0.0)
                port_arcs[(u, lu, v)].append(f)
                city_arcs[pair.city][(u, v)].append(f)
                (source if u == pair.pcell else outflow[(u, lu)]).append(f)
                if v == pair.ccell:
                    sink.append(f)
                    if lv:
                        excess.append((f, float(lv)))
                else:
                    inflow[(v, lv)].append(f)
                    cell_in[v].append(f)
            lp.row([(f, 1.0) for f in source] + [(s, -1.0)], 0.0, 0.0)
            lp.row([(f, 1.0) for f in sink] + [(s, -1.0)], 0.0, 0.0)
            for node in set(inflow) | set(outflow):
                lp.row([(f, 1.0) for f in inflow[node]] + [(f, -1.0) for f in outflow[node]],
                       0.0, 0.0)
            if "pairin" in opts:
                for v, fs in cell_in.items():
                    lp.row([(f, 1.0) for f in fs] + [(z(v), -1.0)], None, 0.0)
        if tied:
            choose = float(geo.reqs[port].choose)
            lp.row([(s, 1.0) for s in tied], choose, choose)
        if "port" in opts:
            _tree_rows(lp, geo, z, {(v, (u, lu)): fs for (u, lu, v), fs in port_arcs.items()})
    if "city" in opts:
        for arcs in city_arcs.values():
            _tree_rows(lp, geo, z, {(u, v): fs for (u, v), fs in arcs.items()})
    incident = collections.defaultdict(list)
    for key, var in edge.items():
        for cell in key:
            if cell in geo.free:
                incident[cell].append(var)
    for cell, ys in incident.items():
        for var in ys:
            lp.row([(var, 1.0), (z(cell), -1.0)], None, 0.0)
        if degree and len(ys) == 4:
            if "deg3z" in opts:
                lp.row([(var, 1.0) for var in ys] + [(z(cell), -3.0)], None, 0.0)
            else:
                lp.row([(var, 1.0) for var in ys], None, 3.0)
    if excess:
        lp.row(excess, None, float(max_excess))
    return lp


def _tree_rows(lp: Lp, geo: fast._Geometry, z, arcs: dict) -> None:
    """arcs maps (cell, other end) to the flows that use that arc; the arcs at one cell
    together carry at most the cell's tile."""
    at = collections.defaultdict(list)
    for (cell, _), flows in arcs.items():
        if cell not in geo.free:
            continue
        if len(flows) == 1:
            x = flows[0]
        else:
            x = lp.var()
            for f in flows:
                lp.row([(f, 1.0), (x, -1.0)], None, 0.0)
        at[cell].append(x)
    for cell, xs in at.items():
        lp.row([(x, 1.0) for x in xs] + [(z(cell), -1.0)], None, 0.0)


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    path = sys.argv[1] if len(sys.argv) > 1 else root / "data/instances/europe.json"
    inst = Instance.load(path)
    geo = fast._Geometry(inst, requirements(inst))
    ctx = fast._Context(geo, fast._Clock(600.0), fast.DEFAULT_WORKERS, False, [])
    value, released = fast._min_release(ctx, {}, 0)
    names = {p.index: f"{p.port}->{p.city}" for p in geo.pairs}
    print(f"release step: cost {value}, pairs that can detour: "
          f"{sorted(names[i] for i in released)}")

    def show(label: str, caps: dict, opts: str, degree: bool = True, excess: int = value):
        start = time.perf_counter()
        bound = tile_lp(geo, caps, excess, set(opts.split(",")) - {""}, degree).solve()
        text = "infeasible" if bound is None else f"{bound:8.3f}"
        print(f"{label:52s} {opts or 'plain':24s} LP {text}  ({time.perf_counter() - start:.1f} s)")

    both = {i: 2 for i in released}
    for opts in ("", "pairin", "port", "city", "port,city", "port,city,deg3z"):
        show("all detour candidates with cap 2", both, opts)
    for i in sorted(released):
        for opts in ("", "port,city,deg3z"):
            show(f"only {names[i]} with cap 2", {i: 2}, opts)
    show("every pair with cap 2", {p.index: 2 for p in geo.pairs}, "pairin")
    show("every pair with cap 2", {p.index: 2 for p in geo.pairs}, "port,city,deg3z")
    show("every pair pinned, no degree rule", {}, "port,city", degree=False, excess=0)
    return 0


if __name__ == "__main__":
    sys.exit(main())
