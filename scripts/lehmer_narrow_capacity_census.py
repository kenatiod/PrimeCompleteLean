#!/usr/bin/env python3
"""Necessary smooth-index filters for Lehmer-normalized Pell parameters.

For each set Q of at most k omitted odd allowed primes, consider Δ equal
to the product of all remaining odd primes, or twice that product (skip
Δ=2). The parameter is D=2Δ, so both possible 2-adic normalizations are
included. This is a census of branch-index hypotheses, NOT smooth pairs,
prime-complete pairs, exclusions of fundamental solutions, or a verified
finite certificate. No fundamental Pell unit is computed.

Theorems used (CarmichaelPell.lean):
  every n>1 has a primitive q∈Q and n | (q-(D/q))/2;
  τ(n)-1 ≤ |Q|;
  distinct nontrivial divisors of n must be assigned distinct q∈Q,
  with each divisor dividing the assigned local capacity.
Passing a filter is necessary, never sufficient for an actual smooth pair.
The character-matrix coverage constraints are intentionally not applied.
"""
import argparse
import csv
import itertools
import math
import sys
from functools import lru_cache


def first_primes(r):
    primes = []
    p = 2
    while len(primes) < r:
        if all(p % q for q in primes if q * q <= p):
            primes.append(p)
        p += 1
    return primes


def capacity(D, q):
    """q is an odd prime not dividing D; Euler's criterion gives ±1."""
    e = pow(D % q, (q - 1) // 2, q)
    if e == 1:
        return (q - 1) // 2
    if e == q - 1:
        return (q + 1) // 2
    raise ValueError("expected odd unramified prime")


@lru_cache(maxsize=None)
def demands(n):
    """All divisors >1 (not just prime-power divisors)."""
    return tuple(d for d in range(2, n + 1) if n % d == 0)


def has_matching(n, capacities):
    """Exact finite injection test; list positions represent distinct primes."""
    ds = demands(n)
    if len(ds) > len(capacities):
        return False
    eligible = sorted(
        (tuple(i for i, c in enumerate(capacities) if c % d == 0) for d in ds),
        key=len,
    )

    @lru_cache(maxsize=None)
    def search(i, used):
        if i == len(eligible):
            return True
        return any(
            search(i + 1, used | (1 << j))
            for j in eligible[i]
            if not used & (1 << j)
        )

    return search(0, 0)


def census(r, k):
    primes = first_primes(r)
    P = primes[-1]
    odd = primes[1:]
    oddprod = math.prod(odd)
    bound = (P + 1) // 2
    branches = raw = rank = count = matching = index_one_only = 0
    for Q in itertools.combinations(odd, k):
        remaining = oddprod // math.prod(Q)
        for delta in (remaining, 2 * remaining):
            if delta == 2:
                continue
            D = 2 * delta
            caps = tuple(capacity(D, q) for q in Q)
            candidates = set().union(*(demands(c) for c in caps))
            assert all(2 <= n <= bound for n in candidates)
            count_candidates = [n for n in candidates if len(demands(n)) <= k]
            matching_candidates = [n for n in count_candidates if has_matching(n, caps)]
            branches += 1
            raw += bound - 1
            rank += len(candidates)
            count += len(count_candidates)
            matching += len(matching_candidates)
            index_one_only += not matching_candidates
    return (r, P, k, branches, raw, rank, count, matching, index_one_only)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orders", type=int, nargs="+", default=[13, 20, 30, 40])
    parser.add_argument("--max-complement", type=int, default=3)
    args = parser.parse_args()
    if any(r < 1 for r in args.orders) or args.max_complement < 0:
        parser.error("orders must be positive and max-complement nonnegative")
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(("order", "largest_prime", "odd_complement_size", "branches",
                "raw_higher_indices", "after_rank", "after_count",
                "after_matching", "branches_only_index_one"))
    for r in args.orders:
        for k in range(min(args.max_complement, r-1) + 1):
            w.writerow(census(r, k))


if __name__ == "__main__":
    main()
