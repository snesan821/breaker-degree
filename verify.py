"""Numerical and small-case checks of the finite test (A). No input, standard library only."""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from itertools import combinations, product
from math import log, sqrt
import random

getcontext().prec = 50


def sides(n, d):
    """Both sides of (A), with 50 digits."""
    h = sum((D(1)/j for j in range(1, n)), D(0))
    t = sum((1/D(j).sqrt() for j in range(1, n)), D(0))
    m = D(d*n+1)
    return D(d*n).ln()*(D(4).ln()+3*m.ln()+h/2), t*t


def holds(n, d):
    left, right = sides(n, d)
    return left <= right


def cutoff():
    # the printed constants at n = 79
    h = sum(Q(1, j) for j in range(1, 79))
    t = sum((1/D(j).sqrt() for j in range(1, 79)), D(0))
    assert D(79).ln() < D("4.373") and h < Q("5.071") and t > D("16.2535")
    left = Q("1.3885") + (6+2*Q(11, 6)**2)*Q("4.373") + Q("5.071")/2
    right = Q(11, 3)*Q("16.2535")
    assert left < Q("59.56") < Q("59.59") < right
    assert 6+2*Q(11, 6)**2+Q(1, 2) < 14 and 79*11**2 > 42**2
    assert not holds(78, 78) and all(holds(n, n) for n in range(79, 400))
    print("n = 78 sides", *(f"{x:.4f}" for x in sides(78, 78)), "n = 79 sides", *(f"{x:.4f}" for x in sides(79, 79)))
    for n in (79, 100, 319, 1000):
        lo, hi = 1, 2
        while holds(n, hi):
            hi *= 2
        while hi-lo > 1:
            mid = (lo+hi)//2
            lo, hi = (mid, hi) if holds(n, mid) else (lo, mid)
        print(f"n = {n}: the largest degree allowed by (A) is {lo}")


def first_version(n, d):
    """The test of version 1 with its best parameters (K and s large in the best ratio b = (K+d)/s)."""
    big = 1+3*log(d*n+1)
    top = min(n, big+1)
    return any(n*log(1+1/(big+d/b)) > log(1+b*top) for b in (1.01**i for i in range(-1200, 2500)))


def largest(test):
    hi = 1
    while test(hi):
        hi *= 2
    lo = hi//2
    while hi-lo > 1:
        mid = (lo+hi)//2
        lo, hi = (mid, hi) if test(mid) else (lo, mid)
    return lo


def comparison():
    # The other numerical remarks of the paper: the table row, the scan and e in place of 4.
    print("version 1:", *(largest(lambda d: first_version(n, d)) for n in (79, 100, 319, 1000)))
    for n in range(2, 401):
        d = largest(lambda d: first_version(n, d))
        assert d < 2 or holds(n, d)
    gap = {n: sides(n, n)[0]-(D(4).ln()-1)*D(n*n).ln()-sides(n, n)[1] for n in (76, 77, 78)}
    assert gap[76] > 0 > max(gap[77], gap[78])
    print("version 1 covers nothing new for n up to 400, and e in place of 4 passes from n = 77")


def clique_test():
    # Four vertices, weights w/4. A clique, safe weights off it and Q_V > 0 force safety.
    edges = list(combinations(range(4), 2))
    trials = 0
    for graph in range(64):
        near = [1 << i for i in range(4)]
        for j, (a, b) in enumerate(edges):
            if graph >> j & 1:
                near[a] |= 1 << b
                near[b] |= 1 << a
        cliques = [c for c in range(1, 16) if all(not c & ~near[i] for i in range(4) if c >> i & 1)]
        for w in product(range(6), repeat=4):
            q = [Q(1)]
            for s in range(1, 16):
                i = s.bit_length()-1
                q.append(q[s ^ (1 << i)] - Q(w[i], 4)*q[s & ~near[i]])
            if q[15] > 0:
                bad = [s for s in range(16) if q[s] <= 0]
                for c in cliques:
                    if all(s & c for s in bad):
                        trials += 1
                        assert not bad
    print(f"{trials} clique cases passed")


def charge_step(games=2000):
    # Random boards, both players random. The charge of a live set may rise by at most t.
    rng = random.Random(1)
    steps = 0
    for _ in range(games):
        n = rng.randint(1, 6)
        size = rng.randint(n, 14)
        sets = [frozenset(rng.sample(range(size), n)) for _ in range(rng.randint(1, 9))]
        r, a = rng.uniform(.05, 4), rng.uniform(.001, 2)
        h, t = [0.0], [0.0]
        for k in range(1, n+1):
            h.append(h[-1]+1/k)
            t.append(t[-1]+1/sqrt(k))
        y, free, live = [a]*len(sets), set(range(size)), set(range(len(sets)))

        def mass(z):
            return sum(y[i] for i, s in enumerate(sets) if z in s)

        def charge(i):
            left = sets[i] & free
            j = max(len(left)-1, 0)
            return (2*r*(t[n-1]-t[j]) - (h[n-1]-h[j])/2 - r*r*log(y[i]/a)
                    + (0 if left else y[i]) + sum(map(mass, left)))

        while free:
            x = rng.choice(sorted(free))
            old = {i: charge(i) for i in live}
            total = mass(x)
            free.remove(x)
            up = [y[i]/total/len(s & free) if x in s and s & free else 0 for i, s in enumerate(sets)]
            q = {z: sum(u for u, s in zip(up, sets) if z in s) for z in free}
            assert sum(q.values()) <= 1+1e-9
            y = [u+v for u, v in zip(y, up)]
            for i in live:
                steps += 1
                assert charge(i) <= old[i]+sum(q[z] for z in sets[i] & free)+1e-9
            if free:
                z = rng.choice(sorted(free))
                free.remove(z)
                live = {i for i in live if z not in sets[i]}
    print(f"{steps} charge steps passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    cutoff()
    comparison()
    clique_test()
    charge_step()
