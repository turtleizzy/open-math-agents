"""Enumerate cube-target pencil parameters and verify their cubic-field descent."""
import argparse
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import subprocess

from sympy import factorint


def local_planes(modulus, a, b, primitive_prime=None):
    cubes = [pow(x, 3, modulus) for x in range(modulus)]
    for x, cx in enumerate(cubes):
        for y, cy in enumerate(cubes):
            for z, cz in enumerate(cubes):
                if primitive_prime and all(v % primitive_prime == 0 for v in (x, y, z)):
                    continue
                if (cx + cy + cz - 114) % modulus:
                    continue
                if ((a**3+b**3)*x + (b**3-a**3)*y + 2*a*a*b*z) % modulus == 0:
                    return True
    return False


@lru_cache(maxsize=None)
def factors(v):
    return tuple((int(q), int(e)) for q, e in factorint(v).items())


def cube_root_at(q):
    return 114 % q == 0 or q % 3 != 1 or pow(114, (q-1)//3, q) == 1


def thue_coefficients(m):
    cubes = {pow(x, 3, m) for x in range(m)}
    return {d for d in range(m) if any((4*c+d*k-456) % m == 0 for c in cubes for k in cubes)}


def parameters(height):
    # Every integral triple for the squarefree target 114 is primitive.
    assert not local_planes(19, 1, 0, primitive_prime=19)
    possible_odd_b = {t for t in range(8) if local_planes(8, t, 1)}
    assert possible_odd_b == {3, 5}
    moduli = (16, 27, 49, 13, 19, 361, 37, 43, 61, 73)
    permitted = {m: thue_coefficients(m) for m in moduli}
    # a² divides 114-z³. Every prime of 114 has valuation one.
    admissible_a = [a for a in range(1, height+1) if gcd(a, 114) == 1
                    and all(cube_root_at(q) for q, _ in factors(a))]
    rows = []
    for b in range(21, height+1, 21):
        if b % 19 == 0:
            continue
        for a in admissible_a:
            if gcd(a, b) != 1:
                continue
            if b % 2 and a*pow(b, -1, 8) % 8 not in possible_odd_b:
                continue
            delta = a**6-b**6
            if any(delta % m not in permitted[m] for m in moduli):
                continue
            parts = (abs(a-b), a+b, a*a-a*b+b*b, a*a+a*b+b*b)
            if any(not cube_root_at(q) for v in parts for q, _ in factors(v)):
                continue
            valuations = Counter({2: 1})
            for v in parts:
                valuations.update(dict(factors(v)))
            rows.append([a, b, [[q, e % 3] for q, e in sorted(valuations.items()) if e % 3], 0])
    return rows


def run_gp(gp, rows):
    script = (Path(__file__).with_name('covers.gp')).read_text()
    inp = script + '\nR=' + str(rows) + ';\nruncheck(R);\nquit\n'
    proc = subprocess.run([gp, '-fq', '-s', '128M'], input=inp, text=True, capture_output=True)
    if proc.returncode or proc.stderr.strip():
        raise RuntimeError(proc.stderr or f'PARI exited with status {proc.returncode}')
    out = proc.stdout.strip().splitlines()
    if not out or not out[-1].startswith('DONE '):
        raise ValueError('Incomplete descent output')
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, default=1000)
    parser.add_argument('--gp', default='gp')
    args = parser.parse_args()
    # These actual norm equations must leave a covering class containing c-θ.
    controls = [[1, c, [[q, e % 3] for q, e in factors(abs(c**3-114)) if e % 3], c]
                for c in (1, 5, 8, 10, 11, 16, 17, 19, 25, 73)]
    rows = parameters(args.height)
    out = run_gp(args.gp, rows+controls)
    print(f'Parameter bound {args.height}, {len(rows)} pairs after elementary tests.')
    for line in out:
        print(line)


if __name__ == '__main__':
    main()
