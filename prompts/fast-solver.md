# Task: the fastest exact solver for the Train Network Problem on the real map

You are working in this repository. Your goal is **engineering, not complexity theory**:
build an exact solver that finds **and proves** the optimum of the real map
(`data/instances/europe.json`) as fast as possible on this machine, while staying exact
on every instance, not just this one.

## The problem

The frozen definition is `docs/problem.md`. Read it first. In short:

- A grid of `W × H` cells with clouds (blocked), ports and cities. Each port must be
  connected to its `k` nearest cities, measured by grid distance `d` around clouds and
  other terminals. Cities tied at the `k`-th place are chosen by the optimiser.
- You build an undirected network on free cells. A track cell has at most 3 network
  neighbours, and there are no crossings. Routes may not pass through other cities or
  ports. Routes may share track freely.
- Minimise lexicographically: first the total excess `Σ (network distance − d)` over the
  chosen pairs, then the number of track cells used.

The real map is 49 × 55 cells, with 1149 clouds, 6 ports, 23 cities and `k = 9`, giving
54 pairs and 1546 open cells.

## What is already known (use it)

Read `docs/results.md` for the full picture. The points that matter for speed:

**The answer and the baseline**
- The optimum is **total excess 2, 210 tiles** (`data/instances/europe.solution.json`).
  Do not use this file or these numbers inside your solver. They are for checking only.
- `python -m network_solver solve data/instances/europe.json` (CP-SAT, model in
  `network_solver/cpsat.py`) proves it optimal in **about 280 s with 8 workers** on this
  4-core machine. That is the baseline to beat.
- **Worker count matters.** Below 8 workers, CP-SAT drops its LP-based strategies
  (`max_lp`, `reduced_costs`, `quick_restart`), and the tile lower bound stalls at 104 for
  30+ minutes. With 8 it reaches 201 within 3 s. Workers are threads, so more workers
  than cores is fine.

**Where the time goes**
- **Excess is easy.** Phase 1 (minimum excess) takes about 13 s in CP-SAT. Run 6eef41's
  branch-and-bound (`network_solver/exact.py` on branch `fable/run-6eef41`) proves
  excess 2 in **2.5 s**, but cannot finish the tile count in an hour.
- **Tiles are the hard part.** Almost all of the time goes into proving that no
  209-tile network exists. Closing the gap between a lower bound around 201 and the
  incumbent 210 is the real problem.
- **Why excess is 2.** Stuttgart→Paris has a single straight shortest path along
  row 27. All 4 shortest paths of Marseille→Mons cross it at (21, 27). With no crossing
  tile, one of them must detour, and a detour on a grid costs at least 2. See
  `docs/crossing-conflict.html`.

**Structural facts that make the model smaller**
- **Shortest-path DAGs.** A pair with no detour uses only arcs `u→v` with
  `d_p(u) + 1 + d_c(v) = d(p, c)`, so most pairs live in a small DAG.
- **Parity.** Any path that leaves its DAG is at least 2 longer. With total excess `X`,
  at most `X/2` pairs detour: on the real map, exactly one.
- **Slack corridors.** A pair with excess at most `e` stays within cells `u` with
  `d_p(u) + d_c(u) ≤ d + e`. Using `e` = the optimal total excess is exact.
- **Junction bound.** Some optimal network has at most `m(m−1)` T-junctions for `m`
  pairs (runs 6eef41 and 047e06, paper proofs).
- **Sharing.** Routes share track freely, so one port's routes form a tree. The
  network is a union of 6 port trees, coupled only through the degree ≤ 3 rule and the
  tile count. That resembles node-weighted Steiner problems with side constraints.
- **Degree only binds at crossroads,** the free cells with 4 open neighbours. Elsewhere
  it is automatic.

**Things that did not help speed**
- Worst-case algorithms: run b7a3b8's layered DP (branch `fable/run-b7a3b8`) and run
  047e06's frontier DP (branch `fable/run-047e06`) both blow up on the real map.
- The SAT encoding from run 1ce44c has 432 million clauses for the real map.

You may read those branches for code and ideas: `git fetch origin <branch>` and then
`git show origin/<branch>:<path>`. Do not push to them.

## Directions worth trying (suggestions, not requirements)

- **Stronger lower bounds** for the tile phase:
  - per-port flow or cut formulations, since a port's routes form a tree (Steiner
    arborescence ideas);
  - LP relaxations with symmetry removed;
  - Lagrangian relaxation of the degree constraints;
  - bounds from disjoint sub-problems.
- **Better formulations for CP-SAT or a MIP solver.** HiGHS (`pip install highspy`) and
  OR-tools' bundled SCIP are available, and so is CP-SAT with tuned parameters or
  portfolios.
- **Preprocessing:** remove cells no optimal network can use, fix forced cells (for
  example the straight Stuttgart→Paris line), and exploit dominance.
- **Two-stage strategies:** enumerate the (few) possible detouring pairs, solve each
  case's tile problem, and prune by bounds.
- **Warm starts:** a strong incumbent early, from heuristics or local search.
- **Decomposition:** regions or ports that interact weakly.

Measure before and after each idea. Abandon ideas that don't pay off, but record them.

## Requirements

1. **Exact on every instance.**
   - The solver returns an optimal solution, or reports infeasible, for any instance
     `network_solver.instance.Instance` accepts.
   - It must **prove** optimality, not just find a good solution.
   - It must not special-case the real map: no hard-coded cells, pairs, costs or bounds
     from it.
2. **Verified output.** Every solution passes `network_solver.verify.check`, with the
   cost the solver reports.
3. **Correctness evidence** in `tests/`:
   - Agreement with `network_solver.cpsat.solve` on at least 300 random instances from
     `network_solver.generate`: mixed sizes up to 10×10, blocked cells, ties,
     infeasible cases, and positive excess.
   - Agreement on at least 10 perturbed variants of the real map. Use `k` = 7, 8 and 10;
     add or remove a few clouds; drop a port or a city. Compare against CP-SAT with 8+
     workers and a generous time limit.
4. **Benchmark** script `network_solver/bench_fast.py`. It reports wall time to a proved
   optimum on `europe.json` and on the perturbed variants, for your solver and for the
   CP-SAT baseline (8 workers), with the median of 3 runs each.
5. **Report** `docs/fast-solver.md`:
   - the final algorithm and why it is exact;
   - the benchmark table;
   - every approach tried, with its measured effect, including the failures;
   - remaining bottlenecks.
6. **CLI**: `python -m network_solver solve-fast <instance.json> [--out solution.json]`.

**Targets:** under 60 s on the real map is good, under 10 s is excellent. Report
whatever you achieve honestly. A slower solver that is exact beats a fast one that is
not.

## Frozen files

Do not edit `docs/problem.md`, `network_solver/verify.py`, `network_solver/distances.py`
or `network_solver/instance.py`. If you believe one of them is wrong, stop and say so.
Keep the existing test suite green.

## Working rules

- The machine has 4 cores. Use as many threads as helps.
- Commit in small steps with clear messages, and push them to this branch as you go.
  Push only to this branch.
- Keep each individual response well under the output-token limit: write long code and
  analysis to files in pieces, never in one message.
