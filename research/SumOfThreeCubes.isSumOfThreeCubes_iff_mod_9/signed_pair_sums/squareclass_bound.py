"""Enumerate the pair fields at 114 by the size of their signed squarefree coefficient."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import product
from math import prod

from sympy import factorint

from smooth_cofactors import solve_cofactor, squarefree_part
from smooth_radicands import MODULI, possible_differences, scaled_squares
from verify import solve, survives_congruences


@cache
def possible_mask(r, modulus):
    return sum(1 << v for v in possible_differences(r, modulus))


@cache
def square_mask(q, modulus):
    return sum(1 << v for v in scaled_squares(q, modulus))


def is_cube_at_prime(p, n):
    return n % p == 0 or p % 3 == 2 or pow(n, (p-1)//3, p) == 1


def assignments(D):
    """Yield signed r,q with squarefree part of rq equal to positive D."""
    factors = factorint(D)
    if any(e != 1 for e in factors.values()):
        return
    ordinary = [p for p in factors if p not in (2, 19)]
    choices = []
    for p in ordinary:
        possible = []
        if is_cube_at_prime(p, 114):
            possible.append((p, 1))
        if is_cube_at_prime(p, 456):
            possible.append((1, p))
        if not possible:
            return
        choices.append(possible)
    for p in (2, 19):
        choices.append(((p, 1),(1, p)) if D % p == 0 else ((1, 1),(p, p)))
    for row in product(*choices):
        r = prod(a for a, _ in row)
        q = prod(b for _, b in row)
        if r % 3 == 2:
            r, q = -r, -q
        # When p|r, q*w² is -456 mod p. When p|q, 456 is r³ times a sixth power.
        if any(pow((-456*q if r % p == 0 else 456*r) % p, (p-1)//2, p) != 1
               for p in ordinary):
            continue
        if all(possible_mask(r % m, m) & square_mask(q % m, m) for m in MODULI):
            yield r,q


def group_assignments(bound):
    groups = defaultdict(dict)
    class_count = 0
    for D in range(1, bound+1, 3):
        found = False
        for r,q in assignments(D):
            groups[q][r] = D
            found = True
        class_count += found
    return groups, class_count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=100000)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("bound must be positive")
    for d in (10, -5, 25, 34, 82, 121):
        D = squarefree_part(d*(d**3-456))
        assert (squarefree_part(d),squarefree_part(d**3-456)) in set(assignments(D))
    groups, class_count = group_assignments(args.bound)
    candidates = {d for d in range(8) if survives_congruences(d)}
    norm_sums = set()
    forms = 0
    for q, rs in groups.items():
        hits, count = solve_cofactor(q, args.gp)
        forms += count
        for d in hits:
            if d and squarefree_part(d) in rs and survives_congruences(d):
                D = rs[squarefree_part(d)]
                assert D == squarefree_part(d*(d**3-456))
                norm_sums.add(d)
    candidates.update(norm_sums)
    for d in sorted(candidates):
        points, _ = solve(114, d, args.gp)
        if points:
            print(f"Representations of 114: {sorted(points)}")
            return
    print(f"Every pair has positive squarefree radicand greater than {args.bound}. "
          f"Tested {class_count} square classes, {sum(map(len, groups.values()))} assignments, "
          f"{len(groups)} different q and {forms} Thue equations. "
          f"Candidate d outside the sign exceptions: {sorted(norm_sums)}. "
          f"Full pair-sum calculations: {sorted(candidates)}.")


if __name__ == "__main__":
    main()
