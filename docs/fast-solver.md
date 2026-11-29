# Fast exact solver for the Train Network Problem

`network_solver/fast.py` finds **and proves** the optimum of any instance of the problem
in [`docs/problem.md`](problem.md).

```bash
python -m network_solver solve-fast data/instances/europe.json --out solution.json
```

## Result

| | Real map (`europe.json`) | Real map and 14 variants, sum of medians |
|---|---|---|
| Fast solver (`fast.solve`, 4 workers) | **2.4 s** | 27.6 s |
| CP-SAT baseline (`cpsat.solve`, 8 workers) | 656.5 s | 5 207.8 s |
| Speed-up | **277×** | 189× |

Times are wall-clock seconds to a proved optimum, median of 3 runs, on the 4-core
machine. Both solvers prove **total excess 2, 210 tiles** on the real map, and they
agree on all 14 variants. The slowest of the 45 fast runs took 7.6 s. The full table is
under [Benchmark](#benchmark).

The targets were "under 60 s is good, under 10 s is excellent". The real map takes
2.4 s (1.6 to 2.8 s in the benchmark, 1.8 to 7.3 s over 10 further runs).

The definition, the verifier, the distance code and the instance type are untouched.
Nothing in the solver refers to the real map: no cells, pairs, costs or bounds.

## The algorithm

Notation: a *pair* `q = (p, c)` is a port with one of its candidate cities (required or
tied), and `d_q = d(p, c)`. For a network `N` and a valid choice of cities, the *excess*
of a chosen pair is `e_q = dist_N(p, c) − d_q`. The grid is bipartite, so `e_q` is even.
`X*` is the optimal total excess and `T*` the fewest tiles among networks with excess
`X*`.

### 1. Level graphs: a route with bounded excess is a path in a small acyclic graph

Let `d_p(v)` be the grid distance from port `p` to cell `v` through free cells. For a
pair `q` and an even *cap* `L`, the **level graph** `H_q(L)` has

- nodes `(v, ℓ)`: "the route is at `v` after `d_p(v) + ℓ` steps", for `ℓ ∈ {0, 2, …, L}`
  and `v` free (or `v = p` with `ℓ = 0`, or `v = c`). A node is kept only if the city is
  still within reach: `d_p(v) + ℓ + d_c(v) ≤ d_q + L`.
- arcs `(u, ℓ) → (v, ℓ')` for adjacent `u`, `v` with `ℓ' = ℓ + 1 + d_p(u) − d_p(v)`.
  A step away from the port keeps the level, a step back raises it by 2. No arc enters
  the port or leaves the city.

Every arc increases the step count, so `H_q(L)` is acyclic.

**Lemma 1.** A route of `q` with excess `e ≤ L` (a simple path from `p` to `c` with free
interior and `d_q + e` edges) is a path in `H_q(L)` from `(p, 0)` to `(c, e)`. Conversely
such a path is a walk from `p` to `c` with free interior and `d_q + e` edges.

*Proof.* Put the `i`-th cell `v_i` of the route on level `i − d_p(v_i)`. The prefix is a
walk from `p` to `v_i` through free cells, so the level is non-negative, and it is even
by parity. The rest of the route has `d_q + e − i ≥ d_c(v_i)` edges, which is the
keep-condition. Consecutive cells satisfy the arc rule by construction, and the city is
reached after `d_q + e` steps, on level `e`. The converse reads the same equations
backwards. ∎

With `L = 0` the level graph is the pair's **shortest-path DAG**. A pair with cap 0 is
called *pinned*.

### 2. Reach trees: pinned pairs need no variables of their own

All pinned pairs of one port `p` share one set of Boolean arc variables `x[u→v]` on the
port's shortest-path DAG (arcs with `d_p(v) = d_p(u) + 1`, restricted to the union of
the pairs' DAGs), with two kinds of clauses:

- *support:* a used arc that does not start at the port needs a used arc into its tail;
- *arrival:* a routed pair needs a used arc into its city.

**Lemma 2.** Let `E` be a set of grid edges. Every pair in a set `P` of pinned pairs of
`p` has a route of excess 0 inside `E` iff some `x` with all used arcs in `E` satisfies
the support clauses and the arrival clauses of `P`.

*Proof.* (⇐) Start at the used arc into the city and follow support clauses backwards.
Each step lowers `d_p` by one, so after `d_q` steps the chain reaches the port. It is a
path of `d_q` edges inside `E` whose interior cells are free. (⇒) Take one shortest
route per pair and use exactly their arcs, directed away from the port. ∎

On the real map this replaces 55 pair flows (3 999 arc variables) by 6 trees (2 630 arc
variables) and, more importantly, replaces flow-conservation equalities by Horn-style
clauses. It is the single biggest speed-up (see [Approaches tried](#approaches-tried)).

### 3. Two models built from the caps

Both models have a Boolean `y_e` per grid edge and `z_v` per free cell, with
`route variable ⇒ y_e`, `y_e ⇒ z_v` for both ends, and `Σ y_e ≤ 3` over the four edges
of a crossroads (the degree rule only binds there). Selection Booleans `s_q` are fixed
to 1 for required pairs, and each port chooses the right number from its tie group.
Pinned pairs are routed by reach trees, pairs with a positive cap by a unit flow in
their level graph. A flow's excess is the level on which it reaches the city.

- **`tiles(caps, X)`**: every selected pair is routed within its cap, the total excess
  is at most `X`, minimise `Σ z_v`.
- **`release(caps)`**: a selected pair is either routed within its cap, at the cost of
  its excess, or *released* (it gets no route at all) at the cost `cap_q + 2`. Minimise
  the total cost.

**Lemma 3 (tiles is exact for its caps).** The optimum of `tiles(caps, X)` is the fewest
tiles among feasible networks in which every chosen pair has excess at most its cap and
the total excess is at most `X`. The model is infeasible iff there is no such network.

*Proof.* From a model solution take the edges of the flows and, per pinned pair, one
support chain. This network is a subset of the `y` edges, so it obeys the degree rule
and has at most `Σ z_v` tiles. By Lemmas 1 and 2 it connects every chosen pair with
excess at most the pair's level, hence within its cap and with total at most `X`.
Conversely, for a network of that kind take one shortest route per chosen pair. The
union of these routes is a sub-network with no more tiles, and by Lemmas 1 and 2 it is a
model solution with exactly that many tiles. ∎

**Lemma 4 (release is a relaxation).** For every feasible network `N` (with its choice of
cities), `release(caps)` has a solution of cost at most the total excess of `N`. So its
optimum `v` satisfies `v ≤ X*`.

*Proof.* Route the chosen pairs with `e_q ≤ cap_q` along shortest routes of `N` and
release the others. A released pair has `e_q > cap_q`, so `e_q ≥ cap_q + 2` by parity:
its cost is at most its excess. ∎

### 4. The loop

```
caps := 0 for every pair
if tiles(caps, 0) is feasible: return it                       # excess 0
lower := 2
repeat:
    v   := optimum of release(caps)   (with the valid constraint cost ≥ lower)
    Rel := pairs that are released in at least one optimal solution of release(caps)
    raise caps[q] by 2 for every q in Rel
    if tiles(caps, v) is feasible: return it                   # excess v
    (after the second failure: return INFEASIBLE if no network exists at all)
    lower := v + 2
```

`Rel` is found by re-solving with "cost ≤ v and some pair outside `Rel` is released"
until that is infeasible. Each such solve adds at least one pair, and the search for
further optimal solutions is never skipped.

**Theorem.** If the loop returns a network, its excess is `X*` and its tile count is
`T*`. If it reports infeasibility, no feasible network exists.

*Proof.* Consider one iteration, with `caps` the caps before raising and `caps'` after.

1. *`v ≤ X*`* by Lemma 4.
2. *Every network with excess exactly `v` is a solution of `tiles(caps', v)`.* Let `N`
   be such a network. Its image under Lemma 4 costs at most `v`, so it is an optimal
   solution of `release(caps)`. Therefore the pairs it releases lie in `Rel`, and the
   cost bound of Lemma 4 is tight: each released pair has excess exactly `cap_q + 2`.
   So every chosen pair of `N` is within `caps'`, and Lemma 3 applies.
3. *If `tiles(caps', v)` is feasible then `X* = v` and its optimum is `T*`.* The model
   gives a network with excess at most `v` (Lemma 3), and `v ≤ X*`, so `X* = v`. By
   Lemma 3 its optimum is the fewest tiles among the networks within `caps'` with excess
   at most `v`. All of those have excess exactly `X*`, and by step 2 all networks with
   excess `X*` are among them.
4. *If `tiles(caps', v)` is infeasible then `X* ≥ v + 2`.* By step 2 no network has
   excess exactly `v`, by step 1 none has less, and the excess is even.
5. *The constraint `cost ≥ lower` is valid for the next round,* that is,
   `release(caps')` has optimum at least `v + 2`. Map a solution of `release(caps')`
   to one of `release(caps)`: keep everything, but release a pair that uses its new top
   level. The cost does not go up, and it drops by 2 for every released pair whose cap
   was raised. Now take a solution of `release(caps')` of cost `v`. Its image is an
   optimal solution of `release(caps)`. A pair released in both would therefore be in
   `Rel`, its cap would have been raised, and the image would cost less than `v`. So the
   solution releases nothing: it is a network within `caps'` with excess at most `v`,
   which contradicts the infeasibility of `tiles(caps', v)`.
6. *Termination.* If a network exists, `v` rises by at least 2 per round and never
   exceeds `X*`. If none exists, the feasibility check after the second failed round
   says so. That model ignores lengths: per port, an integer flow sends one unit to
   each chosen city through free cells, and an arc may carry flow only on a used edge,
   with the same degree rule. It is feasible iff a feasible network exists.

The first test, `tiles(0, 0)`, is steps 3 and 4 with `v = 0` and no caps raised. An instance in which a port
reaches fewer than `k` cities has no solution by definition and is reported infeasible
before any model is built. ∎

If the enumeration of `Rel` needs more than 64 solves, `Rel` is replaced by "all pairs".
A superset keeps every step of the proof valid and only makes the next models larger.

**Self-check.** Before returning, `solve` runs the independent verifier on the network
and requires that it is feasible and that its cost equals the proved pair `(v, optimum
of the tile model)`. A modelling slip would raise an error instead of returning a wrong
answer.

### 5. What happens on the real map

| Step | Model | Outcome | Time |
|---|---|---|---|
| `tiles(0, 0)` | 6 reach trees | infeasible (the row-27 crossing) | 0.06 s |
| `release(0)` | 6 reach trees, 57 release literals | `v = 2`; `Rel` = {Marseille→Mons, Stuttgart→Paris} after 3 solves | 0.3 s |
| `tiles(caps, 2)` | 6 reach trees (2 630 arcs), 2 level-graph flows with cap 2 (338 arcs); 5 273 Booleans and 9 342 constraints, 3 900 Booleans after presolve | 210 tiles, proved | about 2 s |

So the solver discovers by itself that exactly one of two pairs detours, and by 2. The
other 55 pairs never get a variable outside their shortest-path DAG. The CP-SAT baseline
gives all 57 pairs a slack-2 corridor (16 358 variables, 38 300 constraints) and has to
learn the same fact inside the search.

### 6. Engine settings

Every model is solved by CP-SAT. Two settings matter, both measured below:

- **4 workers on 4 cores**, not 8. The proof is found by CP-SAT's core-based
  sub-solver (`core`, a MaxSAT-style search on the tile objective). More threads than
  cores only take CPU time away from it.
- **Named sub-solvers** `core`, `default_lp`, `no_lp` when there are at most 5 workers.
  This is what CP-SAT picks by itself for these models at 4 workers. Naming them
  guarantees that `core` is present.

CP-SAT is non-deterministic with several workers, so run times vary between runs. The
answer does not.

## Benchmark

`python -m network_solver.bench_fast` produced the table. Its raw records are in
[`fast-solver-bench.jsonl`](fast-solver-bench.jsonl).

- **Machine:** 4 cores (Intel Xeon, 2.3 GHz), 15 GB RAM, OR-tools 9.15, Python 3.13.
- **What is timed:** the whole call, from the `Instance` to a verified solution with a
  proof: model building, every CP-SAT call and the final check with
  `network_solver.verify`. Each run is a fresh solve.
- **Fast solver:** `fast.solve`, 4 workers. **Baseline:** `cpsat.solve`, 8 workers (its
  documented setting, below 8 it cannot prove the real map).
- **Runs:** 3 per solver and instance. The median is reported, with the three times in
  brackets, sorted. The limit was 1 hour per run.
- **Instances:** the real map and 14 perturbed variants from
  `network_solver/variants.py`: `k` = 7, 8 and 10, one port or one city dropped, 4 to 6
  clouds added on cells that lie on shortest paths, 4 to 6 border clouds removed, and
  combinations.

| Instance | Optimum (excess, tiles) | Fast solver, median s (runs) | CP-SAT baseline, median s (runs) | Speed-up |
|---|---|---|---|---|
| `europe` (the real map) | (2, 210) | 2.4 (1.6, 2.4, 2.8) | 656.5 (595.9, 656.5, 1075.0) | 277.0x |
| `k7` | (0, 179) | 0.5 (0.5, 0.5, 0.6) | 5.7 (5.0, 5.7, 7.2) | 10.7x |
| `k8` | (0, 196) | 0.7 (0.7, 0.7, 0.8) | 13.4 (12.2, 13.4, 15.9) | 18.3x |
| `k10` | (4, 227) | 4.6 (4.5, 4.6, 5.8) | 903.9 (870.0, 903.9, 1392.8) | 197.8x |
| `drop-port-Grimsby` | (2, 175) | 1.7 (1.5, 1.7, 1.9) | 123.7 (105.5, 123.7, 155.9) | 71.1x |
| `drop-port-Marseille` | (0, 172) | 0.8 (0.7, 0.8, 0.9) | 16.5 (13.0, 16.5, 17.7) | 21.4x |
| `drop-city-Mons` | (4, 223) | 4.0 (3.8, 4.0, 7.6) | 1330.4 (989.1, 1330.4, 2010.3) | 333.4x |
| `drop-city-Paris` | (0, 209) | 1.1 (1.0, 1.1, 1.1) | 24.6 (20.3, 24.6, 26.0) | 22.8x |
| `add-clouds-4` | (2, 210) | 1.7 (1.6, 1.7, 2.4) | 265.8 (208.7, 265.8, 279.8) | 156.3x |
| `add-clouds-6` | (2, 217) | 1.5 (1.4, 1.5, 1.5) | 82.6 (76.5, 82.6, 133.1) | 55.8x |
| `remove-clouds-6` | (2, 210) | 3.2 (2.8, 3.2, 3.5) | 467.9 (326.4, 467.9, 638.9) | 146.7x |
| `k8-add-clouds-4` | (0, 196) | 0.7 (0.7, 0.7, 0.7) | 10.9 (10.4, 10.9, 11.1) | 15.0x |
| `drop-city-Cologne-remove-clouds-4` | (4, 220) | 3.6 (3.5, 3.6, 3.6) | 1292.8 (1223.5, 1292.8, 1542.9) | 362.1x |
| `k8-drop-port-Hamburg` | (0, 177) | 0.6 (0.6, 0.6, 0.6) | 7.4 (7.3, 7.4, 7.6) | 12.4x |
| `k7-remove-clouds-5` | (0, 179) | 0.6 (0.5, 0.6, 0.6) | 5.7 (5.5, 5.7, 5.8) | 10.3x |

- Every run of both solvers ended with a proof and a verified network, and the two
  solvers agree on every instance. No baseline run reached the 1-hour limit.
- The speed-up is smallest (10× to 23×) where the optimal excess is 0. There a single
  pinned model settles everything, and the baseline is quick as well. It grows where
  pairs must detour: 56× to 277× at excess 2, and 198× to 362× at excess 4.
- The baseline was slower here than the "about 280 s" quoted for the real map in the
  task description: 596, 657 and 1 075 s. Its run time varies a lot between runs. Against
  280 s the speed-up on the real map would still be 118×.
- The whole benchmark took 4.7 hours. The 45 fast runs account for 1.5 minutes of it.

## Correctness evidence

All of it is in `tests/` and runs with `python -m pytest -q`
(69 tests, about 80 s).

| Evidence | Where | Result |
|---|---|---|
| Agreement with `cpsat.solve` on **312 random instances** from `network_solver.generate`: 24 shapes from 3×3 to 10×10, 13 seeds each | `tests/test_fast_solver.py::test_matches_cpsat_on_random_instances` | all agree (same verified cost, or both infeasible) |
| The sample contains the hard cases | `…::test_random_sample_covers_the_hard_cases` | 11 infeasible, 185 with excess 0, 58 with excess 2, 58 with excess ≥ 4, 154 with a real tie choice, 268 with blocked cells, 52 of size 10×10, 45 that need more than one round of the loop |
| Agreement with an **edge-subset brute force** on 3×3 grids (shares no modelling with either solver) | `…::test_matches_brute_force` | 12 of 12 |
| Hand-made instances for each branch: forced crossing (excess 2), a detour of 10 (several rounds and the feasibility check), an instance made infeasible by the degree rule alone, an unreachable city, a port next to its city, a time limit | `tests/test_fast_solver.py` | pass |
| The **real map**: the result equals the stored optimum `europe.solution.json` | `tests/test_fast_variants.py::test_real_map_optimum` | (2, 210) |
| Agreement on the **14 perturbed variants** with the CP-SAT baseline (8 workers, 1-hour limit). The baseline optima are the benchmark's own runs, stored in `tests/data/europe_variants_cpsat.json`. `TRAIN_NETWORK_LIVE_BASELINE=1` re-runs the baseline inside the test | `tests/test_fast_variants.py::test_variant_matches_cpsat` | all 14 agree; the baseline proved every one within the hour |

Beyond the test suite, during development the two solvers were compared on another 400
random instances with more crowded shapes (33 infeasible, 83 with excess 8 or more, up
to 18) and on 28 larger ones (12×12 to 20×20). All agreed.

One bug was caught this way. An early version of the loop stopped looking for further
optimal release solutions when the first one released nothing. On one 6×6 instance it
then returned 11 tiles where the optimum is 10. The enumeration is now unconditional,
and step 2 of the proof states why it has to be.

## Approaches tried

All times are wall-clock seconds on this 4-core machine for the whole solve of the real
map (`europe.json`) unless stated otherwise. "Median of n" means n runs with different
CP-SAT seeds on an otherwise idle machine. CP-SAT run times have a heavy tail, so
differences below about 20 % between two rows of 8 runs are noise.

### What worked, in the order it was found

| # | Step | Measured effect |
|---|---|---|
| 1 | **Split by which pair detours.** With excess 2 exactly one pair leaves its DAG. Giving one pair a cap of 2 and pinning the other 56 makes 55 of the 57 cases LP-infeasible. The LP bound rises from 201.5 (every pair with slack) to 204.7 and 207.5 for the two live cases. | CP-SAT with 8 workers on one case: 6 to 11 s (4 formulations). The baseline needs minutes for the same proof. |
| 2 | **Release relaxation instead of 57 cases.** One model finds the fewest pairs to release (1), and three solves find all pairs that can be it (2). | 0.85 s for the three solves, then 10.3 s for one tile model with two gated pairs. First complete pipeline: **median 12.0** of 5 (7.1–17.1). |
| 3 | **Caps raised per pair, in a loop** (the algorithm above). It replaced a general fallback that gave every pair a level graph up to the optimal excess. | Variant `k10` (excess 4): the fallback gave no answer in 600 s (on a busy machine), the loop took 17.8 (median of 3, idle machine). |
| 4 | **Delaying the "does any network exist" check** to the second failed round. It is the largest model and only matters for infeasible instances. | The check took 6.8 s on `k10` (busy machine). It is no longer run there. |
| 5 | **Reach trees for pinned pairs** instead of one flow per pair (Lemma 2). | 8 workers: median 12.0 → **4.3** of 8 (3.6–5.6). `k10`: 17.8 → 6.7. `k8`: 1.9 → 1.2. |
| 6 | **4 workers instead of 8**, with the sub-solvers named. | Median **2.4** of 10 (1.8–7.3). Sum of the medians over the real map and 12 variants, 3 runs each: 44.2 with 8 workers, 35.1 with 5, 29.6 with 4, 28.1 with 4 and named sub-solvers. |

The final solver is also faster than the baseline away from the real map. On 400 crowded
random instances up to 10×10 it needed 33 s in total against 214 s, and under 1 s on two
instances with excess 18 that take the baseline 26 to 27 s.

### What did not help

"Flow model" is the pipeline of step 3, before reach trees. Its reference times are
12.0 (default CP-SAT settings, median of 5) and 8.2 (`symmetry_level = 0`, median of 8,
with one run of 61.6). "Reach model" is the final model. Each row is a median of 5 to 8
runs, compared with the reference measured with the same settings.

| Idea | Model | Result | Reference |
|---|---|---|---|
| **HiGHS as the MIP solver**, on one case with the strongest formulation | case model | 41 s for the Marseille→Mons case (root bound 206.5, 208.2 after cuts, optimum found after 18 s) | CP-SAT: 6 to 8 s |
| **Stronger LP: tile ≥ inflow of each pair at the cell.** No new variables. LP bound of the tile model 194.7 → 202.8 | flow | 11.8 | 8.2 |
| … plus `Σ y_e ≤ 3·z_v` at crossroads | flow | 9.6 | 8.2 |
| **Port trees:** the routes of one port enter a cell through one arc, tied to the tile (LP 203.4) | flow | 9.6 | 8.2 |
| **Port trees, city trees and the degree link** (LP 204.3, the strongest tested) | flow | 16.1 | 8.2 |
| **Turn variables with crossing constraints:** a straight east–west route and a straight north–south route cannot share a cell | LP only | LP bound of one case 198.3 → 199.4 for 2.5 times the variables. Not pursued | |
| **Canonical routes:** define "reached" literals from the edges and force every flow onto the first reached predecessor, so that the edges determine all flows | flow | 9.9, with a tighter spread (9.1–15.6). Superseded by reach trees, which remove the flows | 8.2 |
| **Edges and tiles forced to be exactly the used ones** | flow | 12.1 | 8.2 |
| **At most one used arc into a cell** per reach tree | reach, 8 workers | 4.3 | 4.3 |
| **No dead-end arcs** in reach trees | reach, 4 workers, 13 instances | 31.8 | 29.6 |
| `symmetry_level = 0` | flow | 7.8 and 8.2 in two batches, with runs of 22.8 and 61.6 | 12.0 |
| `symmetry_level = 0` | reach, 4 workers, 13 instances | 30.2 | 29.6 |
| `linearization_level = 2` | flow | 15.1 (5.8–27.1) | 12.0 |
| `linearization_level = 0` | reach, 8 workers | 4.3 | 4.3 |
| 16 workers | flow | 25.1 | 12.0 |
| 4 workers | flow | 11.5. With flows the worker count hardly matters between 4 and 8 | 12.0 |
| **Core-based search alone**, 1 worker | flow / reach | 62 / 19.7. The other workers prove nothing themselves, but they supply the incumbent and shared clauses | 12.0 / 4.3 |
| **Several core workers** with different assumption orders | flow | 8.3 to 15.5 depending on the mix | 8.2 |
| **Four core workers and nothing else** | reach, 4 workers | 2.4, and 28.1 over 13 instances | 2.5, and 28.1 |
| `max_hs` and `lb_tree_search` in the portfolio | flow | 13.9 | 12.0 |
| **Worst-case algorithms** from earlier work (layered DP, frontier DP, SAT encoding) | | Not tried again: `docs/results.md` reports that none of them finishes the real map | |

The LP bounds in this table can be reproduced with `python scripts/lp_bounds.py`.
Canonical routes, the at-most-one variant and exact edges are options of `fast.py` in
commit `3cfa37a`. The CP-SAT versions of the linking constraints were not kept; their LP
rows are in the script.

### Two facts that explain most of the above

- **The tile bound is a SAT-style proof, not an LP proof.** In every fast run the bound
  is raised by CP-SAT's `core` worker (about 110 cores on top of the 95 tiles it gets
  from presolve), and the last one or two tiles take most of the time. The LP workers
  stall at 204 on the flow model and at about 145 on the reach-tree model, and the
  reach-tree model is still twice as fast.
- **Two of the 210 tiles are the price of the no-crossing rule.** Without the degree
  rule the optimum is 208 tiles at excess 0 (HiGHS, 7.8 s; LP bound 206.3).

## Remaining bottlenecks

- **The last tile of the bound.** About 2 of the 2.4 s on the real map are one CP-SAT
  call, and most of that is its core-based search closing the last one or two tiles.
  The time varies between runs (1.6 to 7.3 s over 13 runs). A problem-specific bound
  that accounts for crossings would attack exactly this part. The LP relaxations
  tested here do not.
- **Instances with many detours.** Each round of the loop raises the bound by 2, and
  each pair that might detour gets a level-graph flow. Variants with excess 4 take 3.5
  to 7.6 s, of which about 1 s is the enumeration of the released pairs. An instance where
  dozens of pairs can detour would lose the advantage of pinning.
- **Infeasible large instances.** Infeasibility is proved by a flow model over the whole
  grid (one integer flow per port). It took 6.8 s on a real-map variant, on a busy
  machine, when it was still run early. It is now run only after two failed rounds.
- **Python overhead** is about 0.3 s on the real map (distances 0.12 s, three model
  builds of 0.04 s each, verification 0.03 s). It is 10 % of the total now and would
  dominate only if the search became much faster.
- **CP-SAT is the only engine.** The solver inherits its non-determinism and its
  version-dependent portfolio. The sub-solvers are named for that reason, but a new
  OR-tools release can still shift the timings.
