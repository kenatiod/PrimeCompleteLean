#!/usr/bin/env python3
"""Exact projected internal-kernel signatures and conditioned matching.

Necessary tests for prime-complete pairs. No fundamental-unit computations
in the census. Parity-unknown branches are left at the smoothness-only
filter. See docs/LEHMER_SIGNATURE_CENSUS.md.
"""
import argparse
import csv
import itertools
import math
import sys
from functools import lru_cache

from lehmer_coverage_census import (
    MatrixCensus, add_row, v2, demands, has_matching, fundamental, factor, KNOWN,
    check_known, check_reference,
)


@lru_cache(maxsize=None)
def signature_matching(n, caps, signature):
    """Check injection from every nontrivial divisor to a distinct prime.

    Signature bit j = 1 for (b/q_j)=-1, only at even capacities.
    At even c, the rank either divides c/2 (+) or divides c but
    not c/2 (-). At odd c the original divisor condition applies.
    Coverage also requires each negative-sign prime's full 2-part in n.
    """
    if any(signature >> j & 1 and n % (1 << v2(c))
           for j,c in enumerate(caps)):
        return False
    eligible = []
    for d in demands(n):
        row = []
        for j,c in enumerate(caps):
            if c % d:
                continue
            if c % 2 == 0 and bool(signature >> j & 1) != bool((c//2) % d):
                continue
            row.append(j)
        if not row:
            return False
        eligible.append(row)
    eligible.sort(key=len)

    def search(i, used):
        if i == len(eligible):
            return True
        return any(search(i+1, used | (1 << j))
                   for j in eligible[i] if not used >> j & 1)
    return search(0, 0)


class SignatureCensus(MatrixCensus):
    def caps_and_signatures(self, mask, qs, parity_known):
        caps = tuple(
            (self.primes[i] - (-1 if (self.symbol[i] & mask).bit_count() % 2 else 1)) // 2
            for i in qs
        )
        if not parity_known:
            return caps, None, None
        pivots = {}
        width = mask.bit_count()
        for i in range(1, len(self.primes)):
            if mask & (1 << i):
                x = self.symbol[i] & mask
                x |= ((self.neg[i] + x.bit_count()) % 2) << i
                add_row(pivots, x)
        nullity = width - len(pivots)
        assert nullity > 0, (mask, qs)
        # Reduce each active external row modulo the internal row space.
        # The reduced rows involve only free coordinates of the internal
        # kernel. The columns of this reduced matrix span its exact image.
        piv = sorted(pivots.items(), reverse=True)
        basis = {}
        free_mask = mask ^ sum(1 << i for i in pivots)
        for j,(q,c) in enumerate(zip(qs,caps)):
            if c % 2:
                continue
            x = self.symbol[q] & mask
            for i,row in piv:
                if x >> i & 1:
                    x ^= row
            assert x & ~free_mask == 0
            while x:
                b = x & -x
                basis[b] = basis.get(b,0) | (1<<j)
                x ^= b
        signatures = {0}
        for col in basis.values():
            signatures |= {z ^ col for z in signatures}
        # The zero signature is admissible exactly when the projection
        # has nonzero kernel; all nonzero signatures have nonzero preimages.
        if len(signatures) == 1 << nullity:
            signatures.remove(0)
        assert signatures
        return caps, tuple(sorted(signatures)), nullity

    @staticmethod
    def threshold(caps, signatures):
        if signatures is None:
            return 0
        return min(max((v2(c) for j,c in enumerate(caps) if z >> j & 1),
                       default=0) for z in signatures)

    def census(self, k, witnesses=None):
        counts = dict(branches=0, parity_known=0, parity_unresolved=0,
                      after_matching=0, after_coverage_higher=0,
                      after_signature_higher=0, index_one_rejected=0,
                      previous_whole_excluded=0, signature_whole_excluded=0,
                      additional_whole_excluded=0, additional_higher_removed=0,
                      signature_index_one_only=0, signature_higher_branches=0,
                      unique_projected_signature=0, internal_nullity_one=0,
                      max_internal_nullity=0)
        for qs in itertools.combinations(range(1,len(self.primes)), k):
            oddmask = self.full ^ 1 ^ sum(1 << i for i in qs)
            R = self.oddprod//math.prod(self.primes[i] for i in qs)
            for mask in (oddmask | 1, oddmask):
                if not mask:
                    continue
                parity_known = bool(mask & 1) or R%4 == 1
                caps, signatures, nullity = self.caps_and_signatures(mask,qs,parity_known)
                s = self.threshold(caps,signatures)
                candidates = set().union(*(demands(c) for c in caps))
                matched = [n for n in sorted(candidates) if has_matching(n,caps)]
                previous = [n for n in matched if n % (1<<s) == 0]
                remaining = (previous if signatures is None else
                    [n for n in previous if any(signature_matching(n,caps,z) for z in signatures)])
                index_one_rejected = signatures is not None and 0 not in signatures
                assert index_one_rejected == bool(s)
                old_whole = index_one_rejected and not previous
                new_whole = index_one_rejected and not remaining
                counts["branches"] += 1
                counts["parity_known"] += parity_known
                counts["parity_unresolved"] += not parity_known
                counts["after_matching"] += len(matched)
                counts["after_coverage_higher"] += len(previous)
                counts["after_signature_higher"] += len(remaining)
                counts["index_one_rejected"] += index_one_rejected
                counts["previous_whole_excluded"] += old_whole
                counts["signature_whole_excluded"] += new_whole
                counts["additional_whole_excluded"] += new_whole and not old_whole
                counts["additional_higher_removed"] += len(previous)-len(remaining)
                counts["signature_index_one_only"] += not index_one_rejected and not remaining
                counts["signature_higher_branches"] += bool(remaining)
                if signatures is not None:
                    counts["unique_projected_signature"] += len(signatures)==1
                    counts["internal_nullity_one"] += nullity==1
                    counts["max_internal_nullity"] = max(counts["max_internal_nullity"],nullity)
                if witnesses is not None and new_whole:
                    witnesses.append((2*R if mask&1 else R,
                                      tuple(self.primes[j] for j in qs), caps,
                                      signatures,s,tuple(previous),old_whole))
        assert counts["signature_whole_excluded"] == counts["previous_whole_excluded"]+counts["additional_whole_excluded"]
        assert counts["branches"] == sum(counts[a] for a in (
            "signature_whole_excluded","signature_index_one_only","signature_higher_branches"))
        return counts


def check_signature_reference():
    """Compare against direct enumeration of all nonzero internal kernel vectors."""
    from track2_character_matrix import rows
    for r in (2,3,5,8,13):
        C = SignatureCensus(r)
        for k in range(min(3,r-1)+1):
            for qs in itertools.combinations(range(1,r),k):
                R = C.oddprod//math.prod(C.primes[j] for j in qs)
                for d in (2*R,R):
                    if d==1 or d%4==3:
                        continue
                    mask = sum(1<<j for j,p in enumerate(C.primes) if d%p==0)
                    caps,ss,nullity = C.caps_and_signatures(mask,qs,True)
                    dc = [p for p in C.primes if d%p==0]
                    _,inner = rows(dc,dc)
                    from track2_character_matrix import bit
                    ext = [sum(bit(p,C.primes[j])<<i for i,p in enumerate(dc))
                           if c%2==0 else 0 for j,c in zip(qs,caps)]
                    ref = set()
                    nonzero = 0
                    for w in range(1,1<<len(dc)):
                        if all((x&w).bit_count()%2==0 for x in inner):
                            nonzero += 1
                            ref.add(sum(((x&w).bit_count()%2)<<j for j,x in enumerate(ext)))
                    assert nonzero+1==1<<nullity
                    assert ref==set(ss),(r,d,qs,ref,ss)
                    assert C.threshold(caps,ss)==C.caps_and_threshold(mask,qs,True)[1]


def check_known_signatures():
    from track2_character_matrix import bit
    for m in KNOWN:
        fs=factor(m*(m+1))
        primes=sorted(fs)
        d=math.prod(p for p,e in fs.items() if e%2)
        D=d if d%2==0 else 4*d
        f,fy=fundamental(D)
        x,y,n=f,fy,1
        while x<2*m+1:
            x,y=f*x+D*fy*y,f*y+fy*x
            n+=1
        assert x==2*m+1
        C=SignatureCensus(len(primes))
        qs=tuple(j for j,p in enumerate(primes) if p!=2 and d%p)
        mask=sum(1<<j for j,p in enumerate(primes) if d%p==0)
        caps,ss,_=C.caps_and_signatures(mask,qs,d%4!=3)
        if ss is None:
            continue
        b=math.prod(p for p,e in factor((f+1)//2).items() if e%2)
        z=sum(bit(b,primes[j])<<i for i,(j,c) in enumerate(zip(qs,caps)) if c%2==0)
        assert z in ss,(m,z,ss)
        assert signature_matching(n,caps,z),(m,n,caps,z)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--orders",nargs="+",type=int,default=[13,20,30,40])
    p.add_argument("--max-complement",type=int,default=3)
    p.add_argument("--witnesses-order13",help="optional CSV of all order-13 whole-branch exclusions")
    a=p.parse_args()
    if min(a.orders)<2 or a.max_complement<0:
        p.error("orders must be at least 2 and max-complement nonnegative")
    check_known()
    check_reference()
    check_known_signatures()
    check_signature_reference()
    print("All 28 known starts and exhaustive small-order signature checks passed.",file=sys.stderr)
    w=csv.writer(sys.stdout,lineterminator="\n")
    witnesses=[]
    for i,r in enumerate(a.orders):
        C=SignatureCensus(r)
        for k in range(min(a.max_complement,r-1)+1):
            counts=C.census(k,witnesses if r==13 and a.witnesses_order13 else None)
            if i==0 and k==0:
                w.writerow(("order","largest_prime","odd_complement_size",*counts))
            w.writerow((r,C.primes[-1],k,*counts.values()))
            sys.stdout.flush()
    if a.witnesses_order13:
        with open(a.witnesses_order13,"w",newline="") as f:
            writer=csv.writer(f,lineterminator="\n")
            writer.writerow(("d","Q","capacities","signatures","previous_threshold","previous_candidates","previous_whole_excluded"))
            writer.writerows(sorted(witnesses))


if __name__=="__main__":
    main()
