"""Unbounded-in-normal-height exclusions for individual archived 114 points."""
import json
from itertools import product
from math import prod
from pathlib import Path

from sympy import divisors, factorint


def cube_sum(t):
    return sum(x**3 for x in t)


def admits_partner(A, p):
    A = tuple(x % p for x in A)
    target = cube_sum(A) % p
    for B in product(range(p), repeat=3):
        if cube_sum(B) % p != target:
            continue
        C = tuple((-a-b) % p for a, b in zip(A, B))
        if cube_sum(C) % p == target and any(B) and any(C):
            return True
    return False


def initial_divisors(A, D):
    t = cube_sum(A)
    assert t == 114 * D**3
    index_multiple = prod(q**(e//2) for q, e in factorint(t).items())
    return divisors(3 * index_multiple * prod(abs(t-a**3) for a in A))


def main():
    folder = Path(__file__).resolve().parent.parent
    points = json.loads((folder/'radial_planes_114'/'points.json').read_text())
    assert len(points) == 208
    bad = {5:0, 11:0, 17:0}
    total = 0
    for *a, d in points:
        assert cube_sum(a) == 114*d**3
        obstruction = next((p for p in bad if not admits_partner(a, p)), None)
        if obstruction:
            bad[obstruction] += 1
        total += bool(obstruction or min(a)>0 or max(a)<0)
    assert bad == {5:24, 11:6, 17:1} and total == 44
    a=(-36,19,35)
    ds=initial_divisors(a,3)
    assert len(ds) == 512
    print('Modular exclusions:', bad, 'including same-sign exclusions:', total)
    print('Divisors for (-36,19,35)/3 before pruning:', len(ds))


if __name__ == '__main__':
    main()
