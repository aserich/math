"""Recompute the nine cells in Figure 1 from the saved trials. Standard library only."""
import argparse
import csv
from math import ceil, log, log1p, sqrt
from pathlib import Path


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def rows(path):
    with path.open(newline="") as src:
        yield from csv.DictReader(src)


def summarize(base):
    all_paths = list((base / "results").glob("*.csv"))
    check(len(all_paths) == 33, "Expected 33 trial files")
    integer = {}
    for case in rows(base / "summary/integer.csv"):
        n, b = int(case["n"]), round(10 * float(case["b"]))
        if case["group"] != "main" or b not in (22, 25, 28):
            continue
        key = n, b, int(case["rep"])
        check(key not in integer, f"Duplicate integer diagnostic {key}")
        check(float(case["lp_over_integer"]) > 0 and float(case["bound_margin"]) > 0,
              f"Check the objective gap and integer certificate for {key}")
        integer[key] = int(case["integer_exact"])
    lp = price = miss = agree = fractional = 0
    table = []
    for n in (8, 16, 32):
        d = ceil(128 * log(n) ** 3)
        for b in (22, 25, 28):
            src = base / "results" / f"main_{n:02}_{b}.csv"
            seen = set()
            count = cert = 0
            rho = sqrt(b / 10 * log(n) / d)
            ratio = -d * log1p(-2 * rho**2 / (1 + rho)) / (2 * log(n))
            check(2 < ratio < 3, f"Cell {n, b} outside the target interval")
            for x in rows(src):
                j = int(x["rep"])
                key = n, b, j
                check(j not in seen and (int(x["design"]), int(x["n"]), int(x["b10"])) == (1, n, b),
                      f"Incorrect trial identifiers {key}")
                seen.add(j)
                slack = float(x["half_slack"])
                check(abs(slack) > 1e-9, f"Indeterminate half-edge sign {key}")
                check(x["linear_certificate"] == "strict" and float(x["linear_gap"]) > 0,
                      f"Missing strict LP certificate {key}")
                success = x["linear_status"] == "correct"
                check(x["linear_status"] in ("correct", "wrong", "fractional") and
                      (x["linear_status"] == "fractional") == (int(x["linear_integral"]) == 0) and
                      success == bool(int(x["linear_candidate_truth"])), f"Invalid LP status {key}")
                check(success or slack < 0, f"Sufficient certificate failed to imply success {key}")
                hit = success
                if not int(x["linear_integral"]):
                    check(not success and key in integer, f"Unmatched fractional case {key}")
                    hit = integer.pop(key)
                    fractional += 1
                agree += int(hit == success)
                count += int(success)
                cert += int(slack > 0)
                miss += int(success and slack < 0)
            check(seen == set(range(2000)), f"Missing trials in {src}")
            lp += count
            price += cert
            table.append((n, d, b / 10, ratio, count, cert))
    check(not integer and (lp, price, miss, agree, fractional) == (16805, 7052, 9753, 17999, 10),
          f"Unexpected totals {lp, price, miss, agree, fractional}")
    print(" n     d  beta  I*/log(n)     LP  prices     LP %    price %")
    for n, d, beta, ratio, count, cert in table:
        print(f"{n:2}  {d:4}   {beta:.1f}    {ratio:.4f}   {count:4}  {cert:5}   {count/20:6.2f}     {cert/20:6.2f}")
    print(f"LP recovered {lp}/18000. Half-edge pass count {price}/18000.")
    print(f"LP recovery on price failures {miss}/{18000-price} = {100*miss/(18000-price):.2f}%.")
    print(f"LP and integer recovery indicators agree {agree}/18000. Fractional LP optima {fractional}.")
    return table


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("directory", nargs="?", type=Path, default=Path(__file__).resolve().parents[1] / "benchmark")
    summarize(arg.parse_args().directory)
