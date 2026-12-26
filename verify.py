"""Arithmetic and small-case checks. Their only data input is the PDF."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial
import re
import subprocess
import sys


def numbers(pattern):
    return map(Q, re.search(pattern, pdf).groups())


def cutoff():
    n, k, s = numbers(r"Now take D = n ≥ (\d+), K = (\d+)n2, s = (\d+)n")
    L, u, a, v = numbers(r"L ≤ ([\d.]+) \+ (\d+)u, a ≤ ([\d.]+) \+ (\d+)u")
    b, w = numbers(r"≤ t\((\d+) \+ (\d+)u\)")
    n2, x, b2, y = numbers(r"log (\d+) < ([\d.]+) and log (\d+) < ([\d.]+)")
    assert n2 == n*n + 1 and b == b2 and 1 + 3*x <= L
    for arg, lower in [(x, n2), (y, b)]:
        assert sum((arg/16)**i / factorial(i) for i in range(6))**16 > lower
    assert (1+1/(k*n))*L + s/k + Q(1, 2) <= a
    assert (1+1/(k*n))*u <= v and 1 + (k*n+1)/s*(L+1) <= b
    assert (k*n+1)/s*u <= w <= b
    assert a*y < n and 2*a+v*y <= n and 2*v <= n/2
    assert list(numbers(r"ab ≤ \(([\d.]+) \+ (\d+)u\)\(([\d.]+) \+ 2u\) < (\d+)")) == [a, v, y, n]
    print(f"Cutoff {n}: exact constant-term slack {n-a*y}. Both other coefficients pass.")


def clique_test():
    # Four vertices. q[S] = 4^|S| Q_S for weights w_i / 4.
    edges = list(combinations(range(4), 2))
    trials = controls = 0
    for graph in range(64):
        near = [1 << i for i in range(4)]
        for j, (a, b) in enumerate(edges):
            if graph >> j & 1:
                near[a] |= 1 << b
                near[b] |= 1 << a
        cliques = [c for c in range(1, 16)
                   if all(not (c & ~near[i]) for i in range(4) if c >> i & 1)]
        for weights in product(range(6), repeat=4):
            q = [1]
            for s in range(1, 16):
                i = s.bit_length()-1
                rest = s & ~near[i]
                scale = 4**(s.bit_count()-1-rest.bit_count())
                q.append(4*q[s ^ (1 << i)] - weights[i]*scale*q[rest])
            if q[15] <= 0:
                continue
            bad = [s for s in range(16) if q[s] <= 0]
            controls += bool(bad)
            for c in cliques:
                if all(s & c for s in bad):  # outside the clique is safe
                    trials += 1
                    assert not bad, (graph, weights, c)
    assert controls > 0
    print(f"{trials} clique cases passed. Dropping outside safety gave {controls} counterexamples.")


def reserves():
    # A path, a repeated winning set and two unwatched points. Let Breaker
    # take any free point, since the counting inequalities require no strategy.
    pools = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 1)]
    see = [[i for i, a in enumerate(pools) if x in a] for x in range(7)]
    n, s, k = 2, 3, 5
    b = k + max(map(len, see))
    total = 0
    for order in permutations(range(7)):
        free = set(order)
        labels, marks, spent = ([0]*len(pools) for _ in range(3))
        for j, x in enumerate(order):
            free.remove(x)
            if j % 2 or not see[x]:
                continue
            total += 1
            h = sum(s+labels[i] for i in see[x])
            w = {i: 1+k*(s+labels[i])//h for i in see[x]}
            assert sum(w.values()) <= b
            w[see[x][0]] += b-sum(w.values())
            for i in see[x]:
                spent[i] += h-s*len(see[x])
                assert spent[i] <= marks[i] and n*labels[i] <= marks[i]
                assert h*w[i] >= k*(s+labels[i])
                labels[i] += w[i]
                for z in pools[i]:
                    for a in see[z] if z in free else [i]:
                        marks[a] += w[i]
            for i, a in enumerate(pools):
                bank = sum(labels[t] for z in a if z in free for t in see[z])
                assert spent[i]+bank <= marks[i] and n*labels[i] <= marks[i]
    print(f"All {factorial(7)} move orders passed, including {total} watched attacks.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    raw = subprocess.check_output(["pdftotext", "-raw", sys.argv[1], "-"], text=True)
    pdf = " ".join(raw.split())
    cutoff()
    clique_test()
    reserves()
