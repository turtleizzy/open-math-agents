"""Test quadratic resolvents at 114 whose ramified primes lie below a given bound."""

import argparse
from functools import cache
from itertools import product
from math import gcd, prod

from sympy import primerange

from smooth_cofactors import solve_cofactor, squarefree_part
from verify import possible_residues, solve, survives_congruences


MODULI = (8, 9, 7, 13, 19, 27, 16, 25, 31, 37, 43, 49, 61, 73, 81,
          121, 169, 289, 361, 64, 128, 17, 23, 29, 41, 47, 53)


@cache
def squares(modulus):
    return {v*v % modulus for v in range(modulus)}


@cache
def possible_differences(r, modulus):
    ds = {r*s % modulus for s in squares(modulus)}
    return {(d**3-456) % modulus for d in ds & possible_residues(114, modulus)}


@cache
def scaled_squares(q, modulus):
    return {q*s % modulus for s in squares(modulus)}


def squarefree_coefficients(bound, target):
    support = sorted(set(primerange(2, bound+1)) | {2, 19})
    support = [p for p in support if p != 3 and
               any((d**3-target) % p == 0 for d in range(p))]
    for row in product(*[(1, p) for p in support]):
        k = prod(row)
        yield k if k % 3 == 1 else -k


def permitted_pairs(bound):
    rs = list(squarefree_coefficients(bound, 114))
    for q in squarefree_coefficients(bound, 456):
        kept = []
        for r in rs:
            if r*q < 0 or 456 % gcd(r, q):
                continue
            if all(possible_differences(r, m) & scaled_squares(q, m) for m in MODULI):
                kept.append(r)
        if kept:
            yield q, kept


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=43)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("bound must be at least 2")
    # For d≤0 or d≥8, d and d³−456 have the same sign. Handle 0≤d≤7 separately.
    candidates = {d for d in range(8) if survives_congruences(d)}
    tested_q = pairs = 0
    norm_sums = set()
    for q, rs in permitted_pairs(args.bound):
        hits, _ = solve_cofactor(q, args.gp)
        norm_sums.update(d for d in hits if d and squarefree_part(d) in rs
                         and survives_congruences(d))
        tested_q += 1
        pairs += len(rs)
    candidates.update(norm_sums)
    for d in sorted(candidates):
        hits, _ = solve(114, d, args.gp)
        if hits:
            print(f"Representations of 114: {sorted(hits)}", flush=True)
            return
    print(f"Every pair resolvent requires a ramified prime greater than {args.bound}. "
          f"Tested {pairs} pairs (r,q), {tested_q} quadratic norm equations. "
          f"Candidate pair sums outside the small-sign exceptions: {sorted(norm_sums)}. "
          f"Full pair-sum calculations: {sorted(candidates)}.")


if __name__ == "__main__":
    main()
