"""Exact information tests for the dyadic grid. Python 3.10+, standard library.
See README.md. Does not test SAT or a particular interpolation implementation.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path


def check_ints(xs, low=0):
    if any(type(x) is not int or x < low for x in xs):
        raise ValueError(f"Expected integer >= {low}")


def local(n, depth):
    """Sum floor(n/2^k) for k=0,...,depth."""
    return 2*n - (n >> depth) - (n % (1 << depth)).bit_count()


def demand(a, p, reads):
    """Full balls at each attended level. The unseen levels have precision 0."""
    check_ints([a, p], 1)
    if not isinstance(reads, list) or not 1 <= len(reads) <= a:
        raise ValueError("Need 1..a levels")
    check_ints(reads)
    counts = [0]*len(reads)
    total = cross = 0
    for i in reversed(range(len(reads))):
        cross += total
        need = reads[i] - p + 1 + cross
        D = 1 << (a-i)
        # local(n) lies between (2-1/D)*n-(a-i) and (2-1/D)*n.
        lo = (D*max(need,0))//(2*D-1)
        hi = lo+(a-i)+1
        while lo < hi:
            mid = (lo+hi)//2
            if local(mid, a-i) < need:
                lo = mid+1
            else:
                hi = mid
        counts[i] = lo
        total += lo
    return counts


def uniform(a, degree, p, reads):
    """Exact for a uniform precision on every ball of each level."""
    check_ints([degree])
    counts = demand(a, p, reads)
    n = sum(counts)
    if n <= degree:
        return dict(determines=False, minimum_missed_degree=n,
                    witness_counts=counts, scale_exponent=p-1)
    keep = degree+1
    used = [0]*len(counts)
    for i in reversed(range(len(counts))):
        used[i] = min(keep, counts[i])
        keep -= used[i]
    return dict(determines=True, minimum_missed_degree=n, interpolation_counts=used)


def optimum(u, M):
    """Least worst normalized extra precision. a=2u and degree=M(2L-1).
    Choose p=1. Adding p-1 everywhere shifts both request and target.
    """
    check_ints([u, M], 1)
    a = 2*u
    L = 1 << a
    d = M*(2*L-1)
    def passes(k):
        return sum(demand(a, 1, [1+(k >> i) for i in range(u)])) > d
    # At level zero alone, local(d,a) <= 2*d.
    lo, hi = -1, 2*d
    while hi - lo > 1:
        k = (lo+hi)//2
        if passes(k):
            hi = k
        else:
            lo = k
    return Fraction(u*hi, M*L)


def depth(x, a):
    return (x & -x).bit_length()-1 if x else a+1


def by_ball(a, degree, p, reads):
    """Arbitrary precision on each ball, in grid order -L,...,L-1.
    Dense reference algorithm. Returns exact guaranteed origin precision.
    """
    check_ints([degree])
    check_ints([a, p], 1)
    if not isinstance(reads, list) or len(reads) != 2 << a:
        raise ValueError("Need 2L ball precisions")
    check_ints(reads)
    L = 1 << a
    score = reads.copy()
    nodes = []
    cost = 0
    for _ in range(degree+1):
        j = max(range(2*L), key=score.__getitem__)
        nodes.append(j-L)
        cost += depth(j-L, a)
        for t in range(2*L):
            score[t] -= depth(t-j, a)
    # score[j] includes a self penalty a+1. Remove it in the Lagrange weight.
    guaranteed, drop = min((score[x+L]+a+1+cost-depth(x, a), i)
                           for i,x in enumerate(nodes))
    if guaranteed >= p:
        return dict(determines=True, guaranteed=guaranteed,
                    interpolation_centers=nodes)
    nodes.pop(drop)
    return dict(determines=False, guaranteed=guaranteed,
                roots=[x or 2*L for x in nodes], scale_exponent=guaranteed)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('data', type=Path, help='JSON whose keys follow README.md')
    args = ap.parse_args()
    opts = json.loads(args.data.read_text())
    command = opts.pop('test')
    result = {'uniform': uniform, 'by_ball': by_ball, 'optimum': optimum}[command](**opts)
    print(json.dumps(result, default=str, sort_keys=True))


if __name__ == '__main__':
    main()
