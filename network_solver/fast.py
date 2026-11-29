"""Fast exact solver for the problem in docs/problem.md.

    python -m network_solver solve-fast INSTANCE [--out SOLUTION]

The objective is lexicographic: (1) total excess, (2) track tiles. The solver proves its
answer. docs/fast-solver.md has the full argument and the measurements. The outline:

Level graphs
    For a pair (p, c) and a cap L, the *level graph* has nodes (v, e): cell v reached
    after d_p(v) + e steps, e in {0, 2, ..., L}. An arc u -> v keeps the level when it
    moves away from the port (d_p(v) = d_p(u) + 1) and raises it by 2 otherwise (the
    grid is bipartite, so those are the only cases between free cells). A port-to-city
    path of length d(p, c) + e arrives at the city on level e. With cap 0 the level
    graph is the pair's shortest-path DAG. A unit flow in the level graph is a route
    with excess at most L, and every such route is a flow.

Caps
    Every pair has a cap, 0 at the start. Two models are built from the caps:

    tiles(caps, X)   every selected pair routed within its cap, total excess <= X,
                     minimise tiles;
    release(caps)    a selected pair is either routed within its cap, at the cost of its
                     excess, or *released* (dropped from the network) at the cost
                     cap + 2. Minimise the cost.

    release(caps) is a relaxation of "minimise the total excess": a pair whose excess
    exceeds its cap has excess >= cap + 2. So its optimum v never exceeds the optimal
    excess.

Loop
    1. tiles(0, 0). If feasible, the answer has excess 0.
    2. Solve release(caps): optimum v, and the set Rel of pairs that are released in at
       least one optimal solution. Raise the cap of every pair in Rel by 2.
    3. tiles(caps, v). If feasible, the optimal excess is v. Every network with excess v
       is an optimal solution of the release model of step 2, so its detouring pairs lie
       in Rel and fit the raised caps: the model contains every optimal network, and its
       optimum is the answer.
    4. Otherwise the optimal excess is at least v + 2. Check once that a network exists
       at all (a flow model without lengths), then go back to step 2.

On the real map the loop runs once: one pair must be released, two pairs can be that
pair, and tiles() gives those two a cap of 2 while 55 pairs stay in their DAGs.

Reach trees
    A pair with cap 0 needs no flow of its own. All such pairs of one port share one set
    of arc variables on the port's shortest-path DAG: a used arc needs a used arc into
    its tail, and a routed pair needs a used arc into its city (`_Model._reach_tree`).
    That is the main reason the tile model is small enough for CP-SAT's core-based
    search to prove the bound in seconds.

Nothing in here depends on a particular instance.
"""
from __future__ import annotations

import collections
import dataclasses
import os
import time

from ortools.sat.python import cp_model

from network_solver import verify
from network_solver.distances import PortRequirement, bfs, requirements
from network_solver.instance import Cell, Instance, Solution

# Worker threads. Measured on the 4-core machine (docs/fast-solver.md): 4 workers beat 8,
# because the proof is done by the core-based worker and extra threads only compete
# with it for cores.
DEFAULT_WORKERS = 4 if (os.cpu_count() or 4) <= 4 else min(8, os.cpu_count())
# CP-SAT picks its sub-solvers from the worker count and the model. With few workers we
# name them, so that the core-based search ("core") is always among them.
SMALL_PORTFOLIO = ("core", "default_lp", "no_lp")
SMALL_PORTFOLIO_MAX_WORKERS = 5
# Stop enumerating optimal release sets after this many solves; the released set then
# becomes "every pair", which is always valid (it only makes the next models larger).
MAX_RELEASE_SOLVES = 64
# After this many failed rounds, check that a network exists at all.
FEASIBILITY_CHECK_ROUND = 2
# Extra CP-SAT parameters (name -> value) applied to every solve. For experiments only.
SOLVER_PARAMETERS: dict = {}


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
    """Distances and per-pair level graphs. Shared by every model of one solve."""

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


class _Model:
    """One CP-SAT model for given caps: routes for every candidate pair, edges, tiles
    and the degree rule.

    caps[i] is the level cap of pair i; a missing entry means 0.

    * A pair with cap 0 is *pinned* to its shortest-path DAG. The pinned pairs of one
      port share a reach tree (`_reach_tree`), with no variables per pair.
    * A pair with a positive cap gets a unit flow in its level graph (`_level_flow`).

    With `releasable`, a selected pair may be released instead of routed, and
    `release[i]` is that literal.
    """

    def __init__(self, geo: _Geometry, caps: dict[int, int], *,
                 releasable: bool = False) -> None:
        self.geo = geo
        self.caps = caps
        self.model = model = cp_model.CpModel()
        self.select: dict[int, cp_model.IntVar] = {}
        self.release: dict[int, cp_model.IntVar] = {}
        self.flow_arcs: dict[int, list[tuple[Cell, Cell, cp_model.IntVar]]] = {}
        self.tree_into: dict[str, dict[Cell, list[tuple[Cell, cp_model.IntVar]]]] = {}
        self.excess_vars: list[cp_model.IntVar] = []
        self.excess_coefs: list[int] = []
        self.edge: dict[frozenset, cp_model.IntVar] = {}
        self.tile: dict[Cell, cp_model.IntVar] = {}

        for port, group in geo.by_port.items():
            pinned = []
            for pair in group:
                i = pair.index
                s = model.new_bool_var(f"s{i}")
                self.select[i] = s
                if pair.required:
                    model.add(s == 1)
                if releasable:
                    t = model.new_bool_var(f"t{i}")
                    self.release[i] = t
                    model.add_implication(t, s)
                if caps.get(i, 0) == 0:
                    pinned.append(pair)
                else:
                    self._level_flow(pair)
            if pinned:
                self._reach_tree(port, pinned)
            req = geo.reqs[port]
            if req.tied:
                model.add(sum(self.select[p.index] for p in group if not p.required)
                          == req.choose)
        _add_tiles_and_degree(model, geo, self.edge, self.tile)

    def _edge(self, u: Cell, v: Cell) -> cp_model.IntVar:
        key = frozenset((u, v))
        y = self.edge.get(key)
        if y is None:
            y = self.edge[key] = self.model.new_bool_var("")
        return y

    def _reach_tree(self, port: str, pairs: list[_Pair]) -> None:
        """Routes the pinned pairs of one port without any variable per pair.

        x[u, v] says that arc u -> v of the port's shortest-path DAG is used. Every used
        arc that does not start at the port needs a used arc into its tail, so it hangs
        on a chain of used arcs back to the port (the DAG is acyclic, each arc moves one
        step away from the port). A routed pair needs a used arc into its city. Then the
        used edges hold a path of length d(p, c) from the port to every routed city, and
        conversely the shortest-path tree of any network satisfies these clauses."""
        model = self.model
        pcell = pairs[0].pcell
        arcs: dict[tuple[Cell, Cell], cp_model.IntVar] = {}
        into: dict[Cell, list[tuple[Cell, cp_model.IntVar]]] = collections.defaultdict(list)
        for pair in pairs:
            last = []
            for (u, _, v, _) in self.geo.level_arcs(pair, 0):
                x = arcs.get((u, v))
                if x is None:
                    x = arcs[(u, v)] = model.new_bool_var("")
                    model.add_implication(x, self._edge(u, v))
                    into[v].append((u, x))
                if v == pair.ccell:
                    last.append(x)
            # selected and not released  =>  some used arc enters the city
            clause = last + [self.select[pair.index].Not()]
            if pair.index in self.release:
                clause.append(self.release[pair.index])
            model.add_bool_or(clause)
        for (u, v), x in arcs.items():
            if u != pcell:
                model.add_bool_or([y for _, y in into[u]] + [x.Not()])
        self.tree_into[port] = into

    def _level_flow(self, pair: _Pair) -> None:
        """A unit flow from the port to the city in the pair's level graph. The level on
        which it reaches the city is the pair's excess."""
        model = self.model
        i = pair.index
        active = self.select[i]
        if i in self.release:
            active = active - self.release[i]
        inflow = collections.defaultdict(list)
        outflow = collections.defaultdict(list)
        source, sink, plist = [], [], []
        for (u, lu, v, lv) in self.geo.level_arcs(pair, self.caps[i]):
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
        self.flow_arcs[i] = plist
        model.add(sum(source) == active)
        model.add(sum(sink) == active)
        for node in set(inflow) | set(outflow):
            model.add(sum(inflow[node]) == sum(outflow[node]))

    # -- expressions -----------------------------------------------------------------
    def tiles(self):
        return sum(self.tile.values())

    def excess(self):
        """Total excess of the routed pairs."""
        return sum(c * v for c, v in zip(self.excess_coefs, self.excess_vars))

    def release_cost(self):
        """A released pair has excess above its cap, so at least cap + 2."""
        return sum((self.caps.get(i, 0) + 2) * t for i, t in self.release.items())

    # -- solution --------------------------------------------------------------------
    def solution(self, solver: cp_model.CpSolver) -> Solution:
        """The network of a solved model without released pairs: the flow arcs, and for
        each pinned pair one chain of used tree arcs from its city back to the port."""
        edges = set()
        pairs: dict[str, list[str]] = {p: [] for p in self.geo.by_port}
        for pair in self.geo.pairs:
            if not solver.value(self.select[pair.index]):
                continue
            pairs[pair.port].append(pair.city)
            if pair.index in self.flow_arcs:
                for (u, v, f) in self.flow_arcs[pair.index]:
                    if solver.value(f):
                        edges.add(frozenset((u, v)))
                continue
            into = self.tree_into[pair.port]
            cell = pair.ccell
            while cell != pair.pcell:
                u = next(u for u, x in into[cell] if solver.value(x))
                edges.add(frozenset((u, cell)))
                cell = u
        return Solution(edges=edges, pairs=pairs)


def _add_tiles_and_degree(model: cp_model.CpModel, geo: _Geometry,
                          edge: dict[frozenset, cp_model.IntVar],
                          tile: dict[Cell, cp_model.IntVar]) -> None:
    """A free cell with a used edge is a tile, and it has at most 3 used edges."""
    incident = collections.defaultdict(list)
    for e, y in edge.items():
        for cell in e:
            if cell in geo.free:
                incident[cell].append(y)
    for cell, ys in incident.items():
        z = tile[cell] = model.new_bool_var("")
        for y in ys:
            model.add_implication(y, z)
        if len(ys) == 4:
            model.add(sum(ys) <= 3)


def _feasibility_model(geo: _Geometry) -> cp_model.CpModel:
    """Does any network connect every port to a valid choice of cities? Lengths are
    ignored, so one flow per port is enough: the port sends one unit to each chosen
    city through free cells, and an arc may carry flow only on a used edge."""
    model = cp_model.CpModel()
    edge: dict[frozenset, cp_model.IntVar] = {}
    for port, group in geo.by_port.items():
        pcell = group[0].pcell
        dp = geo.dist_port[port]
        select = {}
        for pair in group:
            select[pair.ccell] = s = model.new_bool_var("")
            if pair.required:
                model.add(s == 1)
        req = geo.reqs[port]
        if req.tied:
            model.add(sum(select[p.ccell] for p in group if not p.required) == req.choose)
        units = geo.instance.k
        inflow = collections.defaultdict(list)
        outflow = collections.defaultdict(list)
        for u in dp:
            if u != pcell and u not in geo.free:
                continue  # cities are endpoints only
            for v in geo.nbrs[u]:
                if v == pcell or v not in dp or not (v in geo.free or v in select):
                    continue
                key = frozenset((u, v))
                y = edge.get(key)
                if y is None:
                    y = edge[key] = model.new_bool_var("")
                g = model.new_int_var(0, units, "")
                model.add(g <= units * y)
                outflow[u].append(g)
                inflow[v].append(g)
        model.add(sum(outflow[pcell]) == units)
        for cell in set(inflow) | set(outflow):
            if cell == pcell:
                continue
            if cell in select:
                model.add(sum(inflow[cell]) == select[cell])
            else:
                model.add(sum(inflow[cell]) == sum(outflow[cell]))
        for cell, s in select.items():
            if cell not in inflow:
                model.add(s == 0)
    _add_tiles_and_degree(model, geo, edge, {})
    return model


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


@dataclasses.dataclass
class _Context:
    geo: _Geometry
    clock: _Clock
    workers: int
    log: bool
    steps: list

    def prove(self, model: cp_model.CpModel) -> cp_model.CpSolver | None:
        """Solves to a proof. Returns the solver, or None when the model is infeasible."""
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(0.01, self.clock.remaining())
        solver.parameters.num_workers = self.workers
        if 1 < self.workers <= SMALL_PORTFOLIO_MAX_WORKERS:
            solver.parameters.subsolvers.extend(SMALL_PORTFOLIO)
        solver.parameters.log_search_progress = self.log
        for name, value in SOLVER_PARAMETERS.items():
            if name == "text_format":  # e.g. nested subsolver_params
                solver.parameters.merge_text_format(value)
            elif isinstance(value, (list, tuple)):
                getattr(solver.parameters, name).extend(value)
            else:
                setattr(solver.parameters, name, value)
        status = solver.solve(model)
        if status == cp_model.OPTIMAL:
            return solver
        if status == cp_model.INFEASIBLE:
            return None
        raise _TimeUp()

    def record(self, step: str, started: float, **info) -> None:
        self.steps.append({"step": step, **info,
                           "seconds": round(self.clock.elapsed() - started, 3)})


def _min_tiles(ctx: _Context, caps: dict[int, int], max_excess: int,
               step: str) -> Solution | None:
    """tiles(caps, X): the fewest tiles with every pair within its cap and total excess
    at most X, or None when no such network exists."""
    started = ctx.clock.elapsed()
    built = _Model(ctx.geo, caps)
    if built.excess_vars:
        built.model.add(built.excess() <= max_excess)
    built.model.minimize(built.tiles())
    solver = ctx.prove(built.model)
    ctx.record(step, started, feasible=solver is not None, excess=max_excess,
               raised=sum(1 for c in caps.values() if c > 0),
               tiles=None if solver is None else round(solver.objective_value))
    return None if solver is None else built.solution(solver)


def _min_release(ctx: _Context, caps: dict[int, int], lower: int) -> tuple[int, set[int]]:
    """release(caps): returns its optimum v and the set of pairs that are released in at
    least one optimal solution. `lower` is a known lower bound on v."""
    started = ctx.clock.elapsed()
    built = _Model(ctx.geo, caps, releasable=True)
    cost = built.excess() + built.release_cost()
    built.model.add(cost >= lower)
    built.model.minimize(cost)
    solver = ctx.prove(built.model)
    assert solver is not None  # releasing every selected pair is always possible
    value = round(solver.objective_value)
    released = {i for i, t in built.release.items() if solver.value(t)}
    built.model.clear_objective()
    built.model.add(cost <= value)
    solves = 1
    while True:  # also when the first optimum releases nothing: another one might
        others = [t for i, t in built.release.items() if i not in released]
        if not others:
            break
        if solves >= MAX_RELEASE_SOLVES:
            released = set(built.release)
            break
        built.model.add_bool_or(others)  # an optimal solution releasing a new pair
        solver = ctx.prove(built.model)
        solves += 1
        if solver is None:
            break
        released |= {i for i, t in built.release.items() if solver.value(t)}
    ctx.record("release", started, cost=value, released=len(released), solves=solves)
    return value, released


def _search(ctx: _Context) -> tuple[Solution | None, int | None]:
    caps: dict[int, int] = {}
    solution = _min_tiles(ctx, caps, 0, "pinned")
    if solution is not None:
        return solution, 0
    lower = 2
    rounds = 0
    while True:
        value, released = _min_release(ctx, caps, lower)
        for i in released:
            caps[i] = caps.get(i, 0) + 2
        solution = _min_tiles(ctx, caps, value, "gated")
        if solution is not None:
            return solution, value
        # With nothing released in any optimal solution, those solutions are networks
        # within the caps, so the tile model cannot be infeasible.
        assert released
        rounds += 1
        if rounds == FEASIBILITY_CHECK_ROUND:
            # The loop ends on its own when a network exists (the bound `lower` rises by
            # 2 per round and never passes the optimal excess). This check is what makes
            # it end when none exists. It is delayed because it is the largest model.
            started = ctx.clock.elapsed()
            exists = ctx.prove(_feasibility_model(ctx.geo)) is not None
            ctx.record("feasibility", started, feasible=exists)
            if not exists:
                return None, None
        lower = value + 2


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
    ctx = _Context(_Geometry(instance, reqs), clock, workers, log, steps)
    try:
        solution, excess = _search(ctx)
    except _TimeUp:
        stats["seconds"] = round(clock.elapsed(), 3)
        return None, stats
    if solution is None:
        stats.update(status="INFEASIBLE", seconds=round(clock.elapsed(), 3))
        return None, stats
    # The network must check out independently, with exactly the proved cost.
    report = verify.check(instance, solution)
    proved = (excess, steps[-1]["tiles"])
    if not report.ok or report.cost != proved:
        raise AssertionError(f"internal error: verifier says {report}, solver proved {proved}")
    stats.update(status="OPTIMAL", optimal=True, excess=report.excess, tiles=report.tiles,
                 seconds=round(clock.elapsed(), 3))
    return solution, stats
