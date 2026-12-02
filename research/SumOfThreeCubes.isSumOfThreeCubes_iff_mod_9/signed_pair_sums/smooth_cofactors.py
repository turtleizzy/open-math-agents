"""Test pair sums d at 114 whose squarefree part of d³−456 has bounded prime factors."""

import argparse
from itertools import product
from math import prod
from sympy import factorint, primerange

from verify import run_gp, solve, survives_congruences


def squarefree_part(value):
    factors = factorint(abs(value))
    return (-1 if value < 0 else 1) * prod(p for p, exponent in factors.items() if exponent % 2)


def possible_cofactors(bound):
    primes = [p for p in primerange(2, bound + 1) if p != 3
              and any((d**3 - 456) % p == 0 for d in range(p))]
    for subset in product(*[(1, p) for p in primes]):
        magnitude = prod(subset)
        yield magnitude if magnitude % 3 == 1 else -magnitude


def solve_cofactor(q, gp):
    program = (f'read("quadratic_norm.gp");\nq={q};\n'
               'visit(Y,d)=if(Y%q==0,print(["hit",Y/q,d]));\n'
               'print(["done",solve_quadratic_norm(-456*q,q,visit)]);\nquit\n')
    rows = run_gp(gp, program, f"squarefree cofactor {q}")
    assert rows[-1][0] == "done", (q, rows)
    hits = set()
    for tag, w, d in rows[:-1]:
        assert tag == "hit" and d**3-456 == q*w**2, (q, w, d)
        hits.add(d)
    return hits, rows[-1][1][-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound", type=int, default=19)
    parser.add_argument("--gp", default="gp")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("bound must be at least 2")
    for d in (1, -1, 7, 8, 10, -8, -5):
        q = squarefree_part(d**3-456)
        hits, _ = solve_cofactor(q, args.gp)
        assert d in hits, (q, d, hits)
    total = forms = 0
    possible = set()
    for q in sorted(possible_cofactors(args.bound), key=abs):
        hits, count = solve_cofactor(q, args.gp)
        forms += count
        total += 1
        possible.update(hits)
        if args.verbose:
            print(f"q={q} gives d={sorted(hits)}", flush=True)
    tested = []
    for d in sorted(possible):
        if not survives_congruences(d):
            continue
        hits, _ = solve(114, d, args.gp)
        if hits:
            print(f"Representations of 114: {sorted(hits)}")
            return
        tested.append(d)
    print(f"Excluded all squarefree cofactors of d³−456 supported on primes ≤ {args.bound}. "
          f"Tested {total} signed cofactors and solved {forms} Thue equations. "
          f"Candidate d from the norm equations: {sorted(possible)}. "
          f"Full pair-sum descent was required for {tested}.")


if __name__ == "__main__":
    main()
