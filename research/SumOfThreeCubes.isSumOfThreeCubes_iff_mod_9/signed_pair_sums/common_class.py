"""List all integral representations for which the three radicands share a square class."""

import argparse
from itertools import combinations_with_replacement, product
from math import prod
from sympy import factorint

from smooth_cofactors import squarefree_part
from verify import run_gp


def exact_cuberoot(value):
    value_abs = abs(value)
    low, high = 0, 1 << ((value_abs.bit_length()+2)//3)
    while low < high:
        middle = (low+high+1)//2
        if middle**3 <= value_abs:
            low = middle
        else:
            high = middle-1
    return (-low if value < 0 else low) if low**3 == value_abs else None


def cofactors(n):
    support = sorted(set(factorint(abs(4*n))) | {2, 3, 7, 13})
    support = [p for p in support if (4*n)%p == 0
               or any((v**3-4*n)%p == 0 for v in range(p))]
    for row in product(*[(1, p) for p in support]):
        magnitude = prod(row)
        yield magnitude
        yield -magnitude


def candidate_sums(n, q, gp):
    program = (f'read("quadratic_norm.gp");\nq={q};\n'
               'visit(Y,d)=if(Y%q==0,print(["hit",Y/q,d]));\n'
               f'print(["done",solve_quadratic_norm(-4*({n})*q,q,visit)]);\nquit\n')
    rows = run_gp(gp, program, f"target {n}, squarefree cofactor {q}")
    if not rows or rows[-1][0] != "done":
        raise RuntimeError(f"Incomplete norm calculation at n={n}, q={q}")
    ds = set()
    for kind, w, d in rows[:-1]:
        assert kind == "hit" and d**3-4*n == q*w*w
        ds.add(d)
    return ds


def solve_target(n, gp):
    if n == 0:
        raise ValueError("At zero all solutions are permutations of (t,-t,0).")
    sums = {0}
    special = exact_cuberoot(4*n)
    if special is not None:
        sums.add(special)
    tests = 0
    for q in cofactors(n):
        sums.update(candidate_sums(n, q, gp))
        tests += 1
    answers = []
    for a,b,c in combinations_with_replacement(sorted(sums),3):
        if (a+b+c)%2:
            continue
        x,y,z = (a+b-c)//2,(a+c-b)//2,(b+c-a)//2
        if x**3+y**3+z**3 != n:
            continue
        radicands = [d*(d**3-4*n) for d in (a,b,c)]
        classes = {squarefree_part(r) for r in radicands if r}
        if len(classes) <= 1:
            answers.append(((x,y,z), next(iter(classes),None)))
    return answers, tests, len(sums)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int, nargs="+")
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    for n in args.target:
        if n == 0:
            print("0: every solution is a permutation of (t,-t,0), t an arbitrary integer.")
            continue
        points,tests,num_sums = solve_target(n, args.gp)
        print(f"{n}: {points}. Tested {tests} signed cofactors and {num_sums} pair sums.",
              flush=True)


if __name__ == "__main__":
    main()
