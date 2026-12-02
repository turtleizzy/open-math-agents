"""Exhaust signed pair sums for 114, without a coordinate height cutoff."""

import argparse
import ast
from functools import cache
from pathlib import Path
import subprocess

from sympy import factorint

DIRECTORY = Path(__file__).resolve().parent
MODULI = (9, 7, 13, 19, 27, 37, 31, 43, 61, 8, 16, 49, 73)
CONTROLS = (
    (1, 2, 3), (2, 3, 4), (8, 12, -11), (-7, 5, 9), (13, -6, 7),
    (19, 17, -14), (31, -27, 11), (6, 28, -17), (-19, 7, 14),
    (3, -22, 30), (11, 10, 9), (5, 9, 7), (17, -13, 5), (8, 17, -19),
    (12, 5, 9),
)


@cache
def possible_residues(target, modulus):
    cubes = {x**3 % modulus for x in range(modulus)}
    return {
        d for d in range(modulus)
        if any((target - x**3 - (d-x)**3) % modulus in cubes for x in range(modulus))
    }


def survives_congruences(d):
    if d == 0:  # This would require an integer cube equal to 114.
        return False
    if any(d % q not in possible_residues(114, q) for q in MODULI):
        return False
    for p, exponent in factorint(abs(d)).items():
        if 114 % p and p % 3 == 1 and pow(114, (p-1)//3, p) != 1:
            return False
        if 114 % p == 0 and exponent > 1:
            return False  # 114 is squarefree, and z^3 is 114 modulo d.
    return True


def run_gp(gp, program, case):
    process = subprocess.run(
        [gp, "-fq", "-s", "300M"], cwd=DIRECTORY, input=program,
        text=True, capture_output=True, check=True,
    )
    if process.stderr.strip():
        raise RuntimeError(f"PARI error at {case}\n{process.stderr}")
    return [ast.literal_eval(line) for line in process.stdout.splitlines()]


def solve(target, pair_sum, gp):
    program = f'read("descent.gp");\nsolve_pair_sum({pair_sum},{target});\nquit\n'
    rows = run_gp(gp, program, f"target {target}, pair sum {pair_sum}")
    if not rows or rows[-1][:3] != ["done", target, pair_sum]:
        raise RuntimeError(f"Incomplete PARI computation at n={target}, d={pair_sum}")
    hits = set()
    for row in rows[:-1]:
        assert row[:3] == ["hit", target, pair_sum], row
        x, y, z = row[3:]
        assert x+y == pair_sum and x**3 + y**3 + z**3 == target, row
        hits.add((x, y, z))
    return hits, rows[-1][5]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp", help="PARI/GP binary")
    parser.add_argument("--height", type=int, default=1000, help="bound on the absolute pair sum")
    parser.add_argument("--start", type=int, default=0, help="skip positive heights up to this bound")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    if not 0 <= args.start < args.height:
        parser.error("the height must be greater than the nonnegative starting bound")

    for point in CONTROLS:
        target = sum(v**3 for v in point)
        hits, _ = solve(target, point[0]+point[1], args.gp)
        assert point in hits, (target, point)
    for target, pair_sum in ((579, 29), (579, -34), (975, -22)):
        hits, _ = solve(target, pair_sum, args.gp)
        assert not hits, (target, pair_sum, hits)

    tested = forms = 0
    for height in range(args.start+1, args.height+1):
        for pair_sum in (-height, height):
            if not survives_congruences(pair_sum):
                continue
            hits, count = solve(114, pair_sum, args.gp)
            if hits:
                print(f"Representations of 114: {sorted(hits)}", flush=True)
                return
            tested += 1
            forms += count
            if args.verbose:
                print(f"Excluded d={pair_sum}, solved {count} binary cubic equations", flush=True)
    print(f"Excluded {args.start} < |x+y| ≤ {args.height}. "
          f"{tested} signed pair sums passed the initial sieve, {forms} cubics reached the Thue solver.")


if __name__ == "__main__":
    main()
