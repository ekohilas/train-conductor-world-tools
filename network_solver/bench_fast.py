"""Benchmark: wall time to a proved optimum, fast solver against the CP-SAT baseline.

    python -m network_solver.bench_fast                       # everything, 3 runs each
    python -m network_solver.bench_fast --only europe k7      # a subset
    python -m network_solver.bench_fast --solvers fast        # skip the slow baseline
    python -m network_solver.bench_fast --table               # print the table only
    python -m network_solver.bench_fast --write-expected      # baseline optima for tests

Instances: data/instances/europe.json and its perturbed variants
(network_solver/variants.py). Every run is a fresh solve in this process, timed with
time.perf_counter around the whole call (model building included), and every solution
is checked with network_solver.verify. Results are appended to a JSON-lines file after
each run, so an interrupted benchmark resumes where it stopped. The table reports the
median over the runs.

The baseline needs minutes per run on the real map, so the full benchmark takes hours.
Run it on an otherwise idle machine.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import statistics
import sys
import time
import warnings

from network_solver import cpsat, fast, verify
from network_solver.instance import Instance
from network_solver.variants import europe_variants

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "docs" / "fast-solver-bench.jsonl"
EXPECTED_PATH = ROOT / "tests" / "data" / "europe_variants_cpsat.json"
SOLVERS = {"fast": fast.solve, "cpsat": cpsat.solve}


def instances() -> dict[str, Instance]:
    base = Instance.load(ROOT / "data/instances/europe.json")
    return {"europe": base, **europe_variants(base)}


def load(path: pathlib.Path) -> list[dict]:
    if not path.exists():
        return []
    with open(path, encoding="utf-8") as f:
        return [json.loads(line) for line in f if line.strip()]


def run_once(name: str, inst: Instance, solver: str, time_limit: float, workers: int) -> dict:
    start = time.perf_counter()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        sol, stats = SOLVERS[solver](inst, time_limit=time_limit, workers=workers)
    seconds = time.perf_counter() - start
    record = {"instance": name, "solver": solver, "workers": workers,
              "seconds": round(seconds, 2), "status": stats.get("status"),
              "optimal": bool(stats.get("optimal")), "cost": None, "verified": None}
    if sol is not None:
        report = verify.check(inst, sol)
        record["verified"] = report.ok
        record["cost"] = [report.excess, report.tiles] if report.ok else None
    if solver == "fast":
        record["steps"] = stats.get("steps")
    return record


def table(records: list[dict], names: list[str]) -> str:
    lines = [
        "| Instance | Optimum (excess, tiles) | Fast solver, median s (runs) | "
        "CP-SAT baseline, median s (runs) | Speed-up |",
        "|---|---|---|---|---|",
    ]
    for name in names:
        cells = {}
        costs = set()
        for solver in SOLVERS:
            runs = [r for r in records if r["instance"] == name and r["solver"] == solver]
            if not runs:
                cells[solver] = (None, "not run")
                continue
            proved = [r for r in runs if r["optimal"] or r["status"] == "INFEASIBLE"]
            for r in proved:
                costs.add(tuple(r["cost"]) if r["cost"] else "infeasible")
            times = sorted(r["seconds"] for r in runs)
            median = statistics.median(times)
            detail = ", ".join(f"{t:.1f}" for t in times)
            if len(proved) < len(runs):
                cells[solver] = (None, f"no proof in {len(runs) - len(proved)} of "
                                       f"{len(runs)} runs ({detail})")
            else:
                cells[solver] = (median, f"{median:.1f} ({detail})")
        if len(costs) > 1:
            cost = "DISAGREE " + str(sorted(map(str, costs)))
        elif costs:
            cost = str(next(iter(costs)))
        else:
            cost = "?"
        f_med, c_med = cells["fast"][0], cells["cpsat"][0]
        speedup = f"{c_med / f_med:.1f}x" if f_med and c_med else ""
        lines.append(f"| {name} | {cost} | {cells['fast'][1]} | {cells['cpsat'][1]} | {speedup} |")
    return "\n".join(lines)


def write_expected(records: list[dict], names: list[str], path: pathlib.Path) -> None:
    """Stores the baseline's proved optimum per instance, for tests/test_fast_variants.py."""
    expected = {}
    for name in names:
        runs = [r for r in records if r["instance"] == name and r["solver"] == "cpsat"]
        proved = [r for r in runs if r["optimal"] and r["verified"]]
        costs = {tuple(r["cost"]) for r in proved}
        if len(costs) > 1:
            raise SystemExit(f"{name}: baseline runs disagree: {costs}")
        if not runs:
            continue
        expected[name] = {
            "optimal": bool(proved),
            "cost": list(costs.pop()) if costs else None,
            "baseline_runs": len(runs),
            "baseline_median_seconds": statistics.median(r["seconds"] for r in runs),
            "workers": runs[0]["workers"],
        }
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        json.dump(expected, f, indent=1, sort_keys=True)
        f.write("\n")
    print(f"wrote {path} ({len(expected)} instances)")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="network_solver.bench_fast", description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--only", nargs="*", help="instance names (default: all)")
    parser.add_argument("--solvers", nargs="*", default=list(SOLVERS), choices=list(SOLVERS))
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--time-limit", type=float, default=3600.0,
                        help="per run, for both solvers")
    parser.add_argument("--out", type=pathlib.Path, default=DEFAULT_OUT)
    parser.add_argument("--table", action="store_true", help="print the table and exit")
    parser.add_argument("--write-expected", action="store_true",
                        help=f"write the baseline optima to {EXPECTED_PATH.relative_to(ROOT)}")
    args = parser.parse_args(argv)

    insts = instances()
    names = [n for n in insts if not args.only or n in args.only]
    records = load(args.out)
    if args.write_expected:
        write_expected(records, names, EXPECTED_PATH)
        return 0
    if not args.table:
        # Fast runs first: they are short, so a partial benchmark is still useful.
        for solver in args.solvers:
            for name in names:
                done = sum(1 for r in records if r["instance"] == name
                           and r["solver"] == solver and r["workers"] == args.workers)
                for _ in range(done, args.runs):
                    record = run_once(name, insts[name], solver, args.time_limit, args.workers)
                    records.append(record)
                    with open(args.out, "a", encoding="utf-8") as f:
                        f.write(json.dumps(record) + "\n")
                    print(f"{name:42s} {solver:6s} {record['seconds']:9.2f}s "
                          f"{record['status']} {record['cost']}", flush=True)
    print(table([r for r in records if r["workers"] == args.workers], names))
    return 0


if __name__ == "__main__":
    sys.exit(main())
