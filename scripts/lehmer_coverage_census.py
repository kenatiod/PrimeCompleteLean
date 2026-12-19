#!/usr/bin/env python3
"""Coverage-aware extension of lehmer_narrow_capacity_census.py.

Exact GF(2) matrix ranks and finite index matching, not a smooth-pair
enumeration or a Lean-certified census. No fundamental units computed in
the census. See docs/LEHMER_COVERAGE_CENSUS.md for normalization and scope.
"""
import argparse
import csv
import itertools
import math
import sys

from lehmer_narrow_capacity_census import first_primes, demands, has_matching, census as smooth_census
from track2_character_matrix import bit, rows, rank, factor, KNOWN


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def add_row(pivots, x):
    while x:
        i = x.bit_length() - 1
        if i in pivots:
            x ^= pivots[i]
        else:
            pivots[i] = x
            return


class MatrixCensus:
    def __init__(self, r):
        self.primes = first_primes(r)
        self.full = (1 << r) - 1
        self.bound = (self.primes[-1] + 1) // 2
        self.neg = [0] + [bit(-1, q) for q in self.primes[1:]]
        self.symbol = [0] + [
            sum(bit(p, q) << j for j, p in enumerate(self.primes) if i != j)
            for i, q in enumerate(self.primes[1:], 1)
        ]
        self.oddprod = math.prod(self.primes[1:])

    def caps_and_threshold(self, mask, qs, parity_known):
        """mask is original squarefree d; normalized D has same symbols at Q."""
        caps = tuple(
            (self.primes[i] - (-1 if (self.symbol[i] & mask).bit_count() % 2 else 1)) // 2
            for i in qs
        )
        # An even squarefree d, or odd d == 1 (mod 4), guarantees odd x1.
        # Otherwise both original fundamental parities must be allowed.
        if not parity_known:
            return caps, 0
        pivots = {}
        width = mask.bit_count()
        for i in range(1, len(self.primes)):
            if mask & (1 << i):
                x = self.symbol[i] & mask
                x |= ((self.neg[i] + x.bit_count()) % 2) << i
                add_row(pivots, x)
        # A genuine odd fundamental supplies a nonzero internal kernel vector.
        assert len(pivots) < width, (mask, qs)
        for s, i in sorted(((v2(c), i) for c, i in zip(caps, qs) if c % 2 == 0),
                           reverse=True):
            # c even iff (-d/q) = +1, precisely the nonzero external-row case.
            assert (self.neg[i] + (self.symbol[i] & mask).bit_count()) % 2 == 0
            add_row(pivots, self.symbol[i] & mask)
            if len(pivots) == width:
                return caps, s
        return caps, 0

    def census(self, k):
        # Count branch-index hypotheses, not actual smooth pairs.
        counts = dict(branches=0, raw_higher_indices=0, after_rank=0,
                      after_count=0, after_matching=0, parity_known=0,
                      parity_unresolved=0, forced_branches=0, max_forced_s=0,
                      initial_index_one_only=0, forced_index_one_rejected=0,
                      after_coverage_higher=0, whole_branch_rejected=0,
                      remaining_index_one_only=0, remaining_higher_branches=0,
                      higher_removed=0, old_cardinality_exclusion=0,
                      after_forced_rank_exclusion=0, after_forced_count_exclusion=0)
        for qs in itertools.combinations(range(1, len(self.primes)), k):
            oddmask = self.full ^ 1 ^ sum(1 << i for i in qs)
            R = self.oddprod // math.prod(self.primes[i] for i in qs)
            for mask in (oddmask | 1, oddmask):
                if not mask:  # d=1 is not a Pell branch.
                    continue
                parity_known = bool(mask & 1) or R % 4 == 1
                caps, s = self.caps_and_threshold(mask, qs, parity_known)
                candidates = set().union(*(demands(c) for c in caps))
                assert all(2 <= n <= self.bound for n in candidates)
                count = [n for n in candidates if len(demands(n)) <= k]
                matched = [n for n in count if has_matching(n, caps)]
                remaining = [n for n in matched if n % (1 << s) == 0]
                counts["branches"] += 1
                counts["raw_higher_indices"] += self.bound - 1
                counts["after_rank"] += len(candidates)
                counts["after_count"] += len(count)
                counts["after_matching"] += len(matched)
                counts["parity_known"] += parity_known
                counts["parity_unresolved"] += not parity_known
                counts["forced_branches"] += bool(s)
                counts["max_forced_s"] = max(counts["max_forced_s"], s)
                counts["initial_index_one_only"] += not matched
                counts["forced_index_one_rejected"] += bool(s)
                counts["after_coverage_higher"] += len(remaining)
                counts["higher_removed"] += len(matched) - len(remaining)
                counts["whole_branch_rejected"] += bool(s) and not remaining
                counts["old_cardinality_exclusion"] += s > k
                counts["after_forced_rank_exclusion"] += bool(s) and not any(n % (1 << s) == 0 for n in candidates)
                counts["after_forced_count_exclusion"] += bool(s) and not any(n % (1 << s) == 0 for n in count)
                counts["remaining_index_one_only"] += not s and not remaining
                counts["remaining_higher_branches"] += bool(remaining)
        assert counts["branches"] == sum(counts[x] for x in
            ("whole_branch_rejected", "remaining_index_one_only", "remaining_higher_branches"))
        assert counts["old_cardinality_exclusion"] <= counts["whole_branch_rejected"]
        assert counts["after_forced_rank_exclusion"] <= counts["after_forced_count_exclusion"] <= counts["whole_branch_rejected"]
        return counts


def fundamental(D):
    """Continued fractions; used ONLY to regression-test known starts."""
    a0 = math.isqrt(D)
    assert a0*a0 != D
    t, h, a = 0, 1, a0
    p0, p1, q0, q1 = 0, 1, 1, 0
    while True:
        p0, p1, q0, q1 = p1, a*p1+p0, q1, a*q1+q0
        if p1*p1-D*q1*q1 == 1:
            return p1, q1
        t = h*a-t
        h = (D-t*t)//h
        a = (a0+t)//h


def check_known():
    """Every known start passes, including unconditional parity safeguards."""
    for m in KNOWN:
        fs = factor(m*(m+1))
        primes = sorted(fs)
        d = math.prod(p for p,e in fs.items() if e%2)
        D = d if d%2 == 0 else 4*d
        f, fy = fundamental(D)
        x, y, n = f, fy, 1
        while x < 2*m+1:
            x, y = f*x+D*fy*y, f*y+fy*x
            n += 1
        assert x == 2*m+1, m
        c = MatrixCensus(len(primes))
        mask = sum(1 << i for i,p in enumerate(primes) if d%p == 0)
        qs = tuple(i for i,p in enumerate(primes) if p != 2 and d%p)
        caps, s = c.caps_and_threshold(mask, qs, d%2 == 0 or d%4 == 1)
        assert n <= c.bound and (n == 1 or has_matching(n, caps)), m
        assert n % (1<<s) == 0, (m,n,s)
        # Independent reference matrix rank check, using compact columns.
        if d%2 == 0 or d%4 == 1:
            ds = [p for p in primes if d%p == 0]
            verified_s = 0
            for j in range(1, max(map(v2,caps), default=0)+1):
                es, ins = rows(ds + [primes[i] for i,a in zip(qs,caps) if v2(a)>=j], ds)
                if rank(es+ins) == len(ds):
                    verified_s = j
            assert s == verified_s, (m,s,verified_s)


def check_reference():
    """Compare original smoothness census and unoptimized character rows.

    Exhaustive for the small orders and complement sizes below.
    """
    for r in (2, 3, 5, 13):
        C = MatrixCensus(r)
        for k in range(min(3, r-1)+1):
            z, old = C.census(k), smooth_census(r, k)
            assert tuple(z[a] for a in (
                "branches", "raw_higher_indices", "after_rank", "after_count",
                "after_matching", "initial_index_one_only")) == old[3:]
            for qs in itertools.combinations(range(1,r), k):
                R = C.oddprod // math.prod(C.primes[i] for i in qs)
                for d in (2*R, R):
                    if d == 1:
                        continue
                    ds = [p for p in C.primes if d%p == 0]
                    mask = sum(1 << i for i,p in enumerate(C.primes) if d%p == 0)
                    caps, s = C.caps_and_threshold(mask, qs, d%4 != 3)
                    direct = tuple((C.primes[j] - (-1 if bit(d,C.primes[j]) else 1))//2
                                   for j in qs)
                    assert caps == direct
                    ref_s = 0
                    if d%4 != 3:
                        for a in range(1, max(map(v2,caps), default=0)+1):
                            es, ins = rows(ds + [C.primes[j] for j,c in zip(qs,caps)
                                                if v2(c)>=a], ds)
                            if rank(es+ins) == len(ds):
                                ref_s = a
                    assert ref_s == s, (r,k,d,s,ref_s)
    # A representative order-13 rejection beyond the coarse count bound.
    C = MatrixCensus(13)
    d = 15192762585
    mask = sum(1<<i for i,p in enumerate(C.primes) if d%p == 0)
    qs = tuple(C.primes.index(q) for q in (17,19,31))
    caps, s = C.caps_and_threshold(mask, qs, d%4 != 3)
    assert (caps,s) == ((8,10,15),3)
    assert len(demands(8)) == len(qs) and not has_matching(8,caps)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orders", nargs="+", type=int, default=[13,20,30,40])
    p.add_argument("--max-complement", type=int, default=3)
    a = p.parse_args()
    if min(a.orders) < 2 or a.max_complement < 0:
        p.error("orders must be at least 2 and max-complement nonnegative")
    check_known()
    check_reference()
    print("All 28 known starts and independent small-order reference checks passed.", file=sys.stderr)
    w = csv.writer(sys.stdout, lineterminator="\n")
    for i,r in enumerate(a.orders):
        c = MatrixCensus(r)
        for k in range(min(a.max_complement,r-1)+1):
            counts = c.census(k)
            if i == 0 and k == 0:
                w.writerow(("order","largest_prime","odd_complement_size",*counts))
            w.writerow((r,c.primes[-1],k,*counts.values()))
            sys.stdout.flush()

if __name__ == "__main__":
    main()
