"""Reconcile all 598 candidates against the three named proof families."""
import csv
import sys
from math import prod
from pathlib import Path

from odd_index_census import Census, indices

ROOT = Path(__file__).resolve().parents[1]


def records(path):
    with (ROOT / "docs" / path).open(encoding="utf8") as f:
        return list(csv.DictReader(f))


def partition():
    whole = {int(r["d"]) for r in records("lehmer_signature_order13_witnesses.csv")}
    odd = records("odd_index_order13.csv")
    extra = {int(r["D"]) for r in odd if r["test"] in ("internal", "combined")}
    fourth = {int(r["D"]) for r in odd if r["test"] in ("predecessor", "successor")}
    C = Census(13)
    groups = {name: set() for name in ("whole", "baseline", "odd", "fourth", "open")}
    for d in range(1, C.full + 1):
        qs = tuple(indices((C.full ^ d) & ~1))
        if len(qs) > 3:
            continue
        D = prod(C.primes[i] for i in indices(d))
        piv = C.pivots(d, qs)
        if len(piv) == d.bit_count():
            case = "odd" if D % 4 == 3 else ("whole" if D in whole else "baseline")
        else:
            case = "open" if C.survives(d, qs, piv) else "fourth"
        groups[case].add(D)
    if (groups["whole"], groups["odd"], groups["fourth"]) != (whole, extra, fourth):
        raise ValueError("witness lists disagree with the census")
    if tuple(map(len, groups.values())) != (61, 139, 107, 18, 273):
        raise ValueError("order-13 partition changed")
    return groups


if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("D", "family"))
    for label, parameters in partition().items():
        out.writerows((D, label) for D in sorted(parameters))
