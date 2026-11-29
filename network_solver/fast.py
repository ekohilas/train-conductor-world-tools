"""Fast exact solver for the problem in docs/problem.md.

    python -m network_solver solve-fast INSTANCE [--out SOLUTION]

The objective is lexicographic: (1) total excess, (2) track tiles. The solver proves its
answer. See docs/fast-solver.md for the full argument and the measurements; the outline:

Level graphs
    For a pair (p, c) and a cap L, the *level graph* has nodes (v, e): cell v reached
    after d_p(v) + e steps, e in {0, 2, ..., L}. An arc u -> v keeps the level when it
    moves away from the port (d_p(v) = d_p(u) + 1) and raises it by 2 otherwise. The
    grid is bipartite, so those are the only cases between free cells. A port-to-city
    path of length d(p, c) + e in the level graph arrives at the city on level e.
    With cap 0 the level graph is the shortest-path DAG of the pair.

Steps (each is one CP-SAT model built from unit flows in level graphs)
    A. Every pair pinned to its shortest-path DAG, minimise tiles. If feasible, the
       optimum has excess 0 and we are done.
    B. Otherwise solve the relaxation R: release as few pairs as possible so that the
       others fit in their DAGs together. With optimum r, every feasible network has at
       least r detouring pairs, so its excess is at least 2r. The candidate set T is the
       union of all optimal solutions of R.
    C. Give the pairs in T a level graph with cap 2, allow at most r of them to leave
       level 0, and minimise tiles. If feasible, the optimal excess is exactly 2r, and
       every network with excess 2r has this form, so the optimum of this model is the
       answer.
    D. Otherwise (rare) the optimal excess is above 2r. Fall back to the general scheme:
       decide feasibility without lengths, minimise excess with a uniform cap that is
       raised until it certifies itself, then minimise tiles at that excess.

Nothing in here depends on a particular instance.
"""
from __future__ import annotations

import collections
import dataclasses
import time

from ortools.sat.python import cp_model

from network_solver import verify
from network_solver.distances import PortRequirement, bfs, requirements
from network_solver.instance import Cell, Instance, Solution

DEFAULT_WORKERS = 8
# Give up enumerating optimal solutions of R after this many new candidates per solve
# round; the candidate set then falls back to "every pair", which is always valid.
MAX_CANDIDATE_ROUNDS = 64


@dataclasses.dataclass(frozen=True)
class _Pair:
    index: int
    port: str
    city: str
    pcell: Cell
    ccell: Cell
    d: int
    required: bool


class _Geometry:
    """Distances and per-pair flow graphs. Shared by every model of one solve."""

    def __init__(self, instance: Instance, reqs: dict[str, PortRequirement]) -> None:
        self.instance = instance
        self.reqs = reqs
        terminals = instance.terminals
        self.free = frozenset(
            (x, y) for x in range(instance.width) for y in range(instance.height)
            if (x, y) not in instance.blocked and (x, y) not in terminals
        )
        self.nbrs = {c: instance.neighbours(c) for c in self.free | terminals}
        self.dist_port = {p: bfs(instance, cell) for p, cell in instance.ports.items()}
        cities = {c for req in reqs.values() for c in req.candidates}
        self.dist_city = {c: bfs(instance, instance.cities[c]) for c in sorted(cities)}
        self.pairs: list[_Pair] = []
        self.by_port: dict[str, list[_Pair]] = {}
        for port, req in reqs.items():
            group = []
            for city in req.candidates:
                pair = _Pair(len(self.pairs), port, city, instance.ports[port],
                             instance.cities[city], req.distance[city], city in req.required)
                self.pairs.append(pair)
                group.append(pair)
            self.by_port[port] = group
        self._level_cache: dict[tuple[int, int], list] = {}
        self._plain_cache: dict[int, list] = {}

    def level_arcs(self, pair: _Pair, cap: int) -> list[tuple[Cell, int, Cell, int]]:
        """Arcs (u, level_u, v, level_v) of the pair's level graph with the given cap.

        Only nodes that can still reach the city within d + cap steps are kept."""
        key = (pair.index, cap)
        if key in self._level_cache:
            return self._level_cache[key]
        dp, dc = self.dist_port[pair.port], self.dist_city[pair.city]
        free, pcell, ccell = self.free, pair.pcell, pair.ccell
        budget = pair.d + cap
        nodes = set()
        for v, dpv in dp.items():
            dcv = dc.get(v)
            if dcv is None or not (v in free or v == pcell or v == ccell):
                continue
            slack = budget - dpv - dcv
            if slack < 0:
                continue
            if v == pcell:
                nodes.add((v, 0))
                continue
            for level in range(0, slack + 1, 2):
                nodes.add((v, level))
        arcs = []
        for (u, level) in nodes:
            if u == ccell:
                continue
            dpu = dp[u]
            for v in self.nbrs[u]:
                if v == pcell:
                    continue
                dpv = dp.get(v)
                if dpv is None:
                    continue
                level_v = level + 1 + dpu - dpv
                if (v, level_v) in nodes:
                    arcs.append((u, level, v, level_v))
        arcs.sort()
        self._level_cache[key] = arcs
        return arcs

    def plain_arcs(self, pair: _Pair) -> list[tuple[Cell, Cell]]:
        """Arcs of the pair's graph with no length bound (both directions)."""
        if pair.index in self._plain_cache:
            return self._plain_cache[pair.index]
        dp, dc = self.dist_port[pair.port], self.dist_city[pair.city]
        free, pcell, ccell = self.free, pair.pcell, pair.ccell
        inside = {v for v in dp if v in dc and (v in free or v == pcell or v == ccell)}
        arcs = sorted(
            (u, v) for u in inside if u != ccell
            for v in self.nbrs[u] if v != pcell and v in inside
        )
        self._plain_cache[pair.index] = arcs
        return arcs


class _Model:
    """One CP-SAT model: a unit flow per candidate pair, edges, tiles, degree rule.

    caps[i] is the level cap of pair i (0 pins it to its shortest-path DAG); None for
    every pair builds the length-free feasibility model instead.

    releasable   pairs may be dropped altogether (relaxation R); `detour[i]` is then the
                 "released" literal. Otherwise `detour[i]` exists for pairs with a
                 positive cap and is true when the pair leaves level 0.
    """

    def __init__(self, geo: _Geometry, caps: dict[int, int] | None, *,
                 releasable: bool = False) -> None:
        self.geo = geo
        self.model = model = cp_model.CpModel()
        self.select: dict[int, cp_model.IntVar] = {}
        self.detour: dict[int, cp_model.IntVar] = {}
        self.arcs: dict[int, list[tuple[Cell, Cell, cp_model.IntVar]]] = {}
        self.excess_vars: list[cp_model.IntVar] = []
        self.excess_coefs: list[int] = []
        self.edge: dict[frozenset, cp_model.IntVar] = {}
        self.tile: dict[Cell, cp_model.IntVar] = {}
        free = geo.free

        for port, group in geo.by_port.items():
            for pair in group:
                i = pair.index
                s = model.new_bool_var(f"s{i}")
                self.select[i] = s
                if pair.required:
                    model.add(s == 1)
                if caps is None:
                    self._plain_flow(pair, s)
                    continue
                cap = caps.get(i, 0)
                t = None
                if releasable or cap > 0:
                    t = model.new_bool_var(f"t{i}")
                    self.detour[i] = t
                    model.add_implication(t, s)
                inflow = collections.defaultdict(list)
                outflow = collections.defaultdict(list)
                source, sink, plist = [], [], []
                for (u, lu, v, lv) in geo.level_arcs(pair, cap):
                    f = model.new_bool_var("")
                    plist.append((u, v, f))
                    model.add_implication(f, self._edge(u, v))
                    if u == pair.pcell:
                        source.append(f)
                    else:
                        outflow[(u, lu)].append(f)
                    if v == pair.ccell:
                        sink.append(f)
                        if lv > 0:
                            self.excess_vars.append(f)
                            self.excess_coefs.append(lv)
                    else:
                        inflow[(v, lv)].append(f)
                    if lv > 0 and lu == 0:
                        model.add_implication(f, t)  # leaving level 0 is a detour
                self.arcs[i] = plist
                active = s - t if releasable else s
                model.add(sum(source) == active)
                model.add(sum(sink) == active)
                for node in set(inflow) | set(outflow):
                    model.add(sum(inflow[node]) == sum(outflow[node]))
            req = geo.reqs[port]
            if req.tied:
                model.add(sum(self.select[p.index] for p in group if not p.required)
                          == req.choose)

        incident = collections.defaultdict(list)
        for e, y in self.edge.items():
            for cell in e:
                if cell in free:
                    incident[cell].append(y)
        for cell, ys in incident.items():
            z = model.new_bool_var("")
            self.tile[cell] = z
            for y in ys:
                model.add_implication(y, z)
            if len(ys) == 4:
                model.add(sum(ys) <= 3)

    def _edge(self, u: Cell, v: Cell) -> cp_model.IntVar:
        key = frozenset((u, v))
        y = self.edge.get(key)
        if y is None:
            y = self.edge[key] = self.model.new_bool_var("")
        return y

    def _plain_flow(self, pair: _Pair, s: cp_model.IntVar) -> None:
        model = self.model
        inflow = collections.defaultdict(list)
        outflow = collections.defaultdict(list)
        plist = []
        for (u, v) in self.geo.plain_arcs(pair):
            f = model.new_bool_var("")
            plist.append((u, v, f))
            model.add_implication(f, self._edge(u, v))
            outflow[u].append(f)
            inflow[v].append(f)
        self.arcs[pair.index] = plist
        model.add(sum(outflow[pair.pcell]) == s)
        model.add(sum(inflow[pair.ccell]) == s)
        for node in set(inflow) | set(outflow):
            if node not in (pair.pcell, pair.ccell):
                model.add(sum(inflow[node]) == sum(outflow[node]))

    # -- expressions -----------------------------------------------------------------
    def tiles(self):
        return sum(self.tile.values())

    def excess(self):
        return sum(c * v for c, v in zip(self.excess_coefs, self.excess_vars))

    def detours(self):
        return sum(self.detour.values())

    # -- solution --------------------------------------------------------------------
    def solution(self, solver: cp_model.CpSolver) -> Solution:
        edges = set()
        pairs: dict[str, list[str]] = {p: [] for p in self.geo.by_port}
        for pair in self.geo.pairs:
            if not solver.value(self.select[pair.index]):
                continue
            pairs[pair.port].append(pair.city)
            for (u, v, f) in self.arcs[pair.index]:
                if solver.value(f):
                    edges.add(frozenset((u, v)))
        return Solution(edges=edges, pairs=pairs)


class _Clock:
    def __init__(self, time_limit: float) -> None:
        self.start = time.perf_counter()
        self.time_limit = time_limit

    def elapsed(self) -> float:
        return time.perf_counter() - self.start

    def remaining(self) -> float:
        return self.time_limit - self.elapsed()


class _TimeUp(Exception):
    """A CP-SAT call stopped without a proof."""

    def __init__(self, best: Solution | None = None) -> None:
        super().__init__("time limit")
        self.best = best


def _run(model: cp_model.CpModel, clock: _Clock, workers: int, log: bool):
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = max(0.01, clock.remaining())
    solver.parameters.num_workers = workers
    solver.parameters.log_search_progress = log
    status = solver.solve(model)
    return solver, status


def _prove(built: _Model, clock: _Clock, workers: int, log: bool):
    """Solves to a proof. Returns the solver, or None when the model is infeasible."""
    solver, status = _run(built.model, clock, workers, log)
    if status == cp_model.OPTIMAL:
        return solver
    if status == cp_model.INFEASIBLE:
        return None
    best = built.solution(solver) if status == cp_model.FEASIBLE else None
    raise _TimeUp(best)


def _detour_candidates(geo: _Geometry, clock: _Clock, workers: int, log: bool,
                       steps: list) -> tuple[int, set[int]]:
    """Solves the relaxation R. Returns (r, T): the least number of pairs that must be
    released so the rest fit in their DAGs, and the union of all optimal release sets."""
    started = clock.elapsed()
    built = _Model(geo, {}, releasable=True)
    built.model.minimize(built.detours())
    solver = _prove(built, clock, workers, log)
    assert solver is not None  # releasing every selected pair is always feasible
    r = sum(solver.value(t) for t in built.detour.values())
    cands = {i for i, t in built.detour.items() if solver.value(t)}
    built.model.clear_objective()
    built.model.add(built.detours() <= r)
    rounds = 0
    while True:
        rest = [t for i, t in built.detour.items() if i not in cands]
        if not rest:
            break
        rounds += 1
        if rounds > MAX_CANDIDATE_ROUNDS:
            cands = set(built.detour)
            break
        built.model.add_bool_or(rest)  # some optimal release set with a new pair
        solver = _prove(built, clock, workers, log)
        if solver is None:
            break
        cands |= {i for i, t in built.detour.items() if solver.value(t)}
    steps.append({"step": "release", "released": r, "candidates": len(cands),
                  "rounds": rounds, "seconds": round(clock.elapsed() - started, 3)})
    return r, cands


def _general(geo: _Geometry, lower: int, clock: _Clock, workers: int, log: bool,
             steps: list) -> tuple[Solution | None, int | None]:
    """Fallback for any instance: returns (optimal solution, optimal excess), or
    (None, None) when no feasible network exists. `lower` is a valid lower bound on the
    total excess."""
    started = clock.elapsed()
    plain = _Model(geo, None)
    solver = _prove(plain, clock, workers, log)
    if solver is None:
        steps.append({"step": "feasibility", "feasible": False,
                      "seconds": round(clock.elapsed() - started, 3)})
        return None, None
    upper = verify.check(geo.instance, plain.solution(solver)).excess
    steps.append({"step": "feasibility", "feasible": True, "excess_upper": upper,
                  "seconds": round(clock.elapsed() - started, 3)})

    # Minimise excess with a uniform cap. The result X is exact once X <= cap: every
    # network with excess <= X keeps each pair within the cap. A cap of `upper` always
    # certifies itself, because the feasibility network fits inside it.
    cap = min(max(lower, 2), upper)
    while True:
        started = clock.elapsed()
        built = _Model(geo, {p.index: cap for p in geo.pairs})
        built.model.add(built.excess() >= lower)
        built.model.minimize(built.excess())
        solver = _prove(built, clock, workers, log)
        if solver is None:
            excess = None
            next_cap = min(2 * cap, upper)
        else:
            excess = round(solver.objective_value)
            next_cap = min(excess, upper)
        steps.append({"step": "excess", "cap": cap, "excess": excess,
                      "seconds": round(clock.elapsed() - started, 3)})
        if excess is not None and excess <= cap:
            break
        assert next_cap > cap
        cap = next_cap

    started = clock.elapsed()
    built = _Model(geo, {p.index: excess for p in geo.pairs})
    built.model.add(built.excess() <= excess)
    built.model.minimize(built.tiles())
    solver = _prove(built, clock, workers, log)
    assert solver is not None
    steps.append({"step": "tiles-general", "tiles": round(solver.objective_value),
                  "seconds": round(clock.elapsed() - started, 3)})
    return built.solution(solver), excess


def _search(geo: _Geometry, clock: _Clock, workers: int, log: bool,
            steps: list) -> tuple[Solution | None, int | None]:
    # A. Excess 0: every pair in its shortest-path DAG.
    started = clock.elapsed()
    built = _Model(geo, {})
    built.model.minimize(built.tiles())
    solver = _prove(built, clock, workers, log)
    steps.append({"step": "pinned", "feasible": solver is not None,
                  "seconds": round(clock.elapsed() - started, 3)})
    if solver is not None:
        return built.solution(solver), 0

    # B. Fewest released pairs, and which pairs can be among them.
    r, cands = _detour_candidates(geo, clock, workers, log, steps)

    # C. Excess 2r with the detours taken by r of the candidates.
    started = clock.elapsed()
    built = _Model(geo, {i: 2 for i in cands})
    built.model.add(built.detours() <= r)
    built.model.minimize(built.tiles())
    solver = _prove(built, clock, workers, log)
    steps.append({"step": "gated", "feasible": solver is not None,
                  "seconds": round(clock.elapsed() - started, 3)})
    if solver is not None:
        return built.solution(solver), 2 * r

    # D. The optimal excess exceeds 2r.
    return _general(geo, 2 * r + 2, clock, workers, log, steps)


def solve(instance: Instance, time_limit: float = 600.0, workers: int = DEFAULT_WORKERS,
          log: bool = False) -> tuple[Solution | None, dict]:
    """Returns (solution, stats). stats["optimal"] is True only for a proved optimum;
    stats["status"] is OPTIMAL, INFEASIBLE or UNKNOWN (time limit)."""
    clock = _Clock(time_limit)
    steps: list[dict] = []
    stats: dict = {"status": "UNKNOWN", "optimal": False, "excess": None, "tiles": None,
                   "steps": steps}
    try:
        reqs = requirements(instance)
    except ValueError:
        # Some port reaches fewer than k cities (docs/problem.md, "Required pairs").
        stats.update(status="INFEASIBLE", seconds=round(clock.elapsed(), 3))
        return None, stats
    geo = _Geometry(instance, reqs)
    try:
        solution, excess = _search(geo, clock, workers, log, steps)
    except _TimeUp:
        stats["seconds"] = round(clock.elapsed(), 3)
        return None, stats
    if solution is None:
        stats.update(status="INFEASIBLE", seconds=round(clock.elapsed(), 3))
        return None, stats
    report = verify.check(instance, solution)
    if not report.ok or report.excess != excess:
        raise AssertionError(f"internal error: verifier disagrees: {report}, excess {excess}")
    stats.update(status="OPTIMAL", optimal=True, excess=report.excess, tiles=report.tiles,
                 seconds=round(clock.elapsed(), 3))
    return solution, stats
