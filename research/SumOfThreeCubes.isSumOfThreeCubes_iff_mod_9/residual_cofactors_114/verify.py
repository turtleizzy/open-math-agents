"""Check cube-free residuals in z³ + m u³ = 114 without a bound on z or u."""
import argparse
import json
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys

from sympy import factorint


TARGET = 114
MODULI = (8, 9, 27, 7, 13, 19, 49, 73, 361)


def local_coefficients(modulus):
    cubes = {pow(x, 3, modulus) for x in range(modulus)}
    return {m for m in range(modulus)
            if any((TARGET-m*c) % modulus in cubes for c in cubes)}


def eligible(m, local):
    for q, e in factorint(m).items():
        if e >= 3 or (TARGET % q == 0 and e != 1):
            return False
        if TARGET % q and q % 3 == 1 and pow(TARGET, (q-1)//3, q) != 1:
            return False
    return all(m % q in residues for q, residues in local.items())


def two_cubes(n):
    if n == 0:
        return (0, 0)
    d = abs(n)
    s = 1
    while s**3 <= 4*d:
        rest = 4*d-s**3
        if rest % (3*s) == 0:
            v = isqrt(rest//(3*s))
            if 3*s*v*v == rest and (s-v) % 2 == 0:
                sign = 1 if n > 0 else -1
                return (sign*(s+v)//2, sign*(s-v)//2)
        s += 1
    return None


def pari_rows(gp, script, candidates):
    script = ('default(nbthreads,1);\ndefault(parisizemax,850000000);\n' + script +
              '\nprint("DONE");\nquit\n')
    proc = subprocess.run([gp,'-fq','-s','128M'],input=script,text=True,capture_output=True)
    stack_message = re.compile(
        r'\s*\*\*\* (?:thue: )?\s*Warning: (?:new maximum stack size = \d+ '
        r'\([^)]*\)\.|increasing stack size to \d+\.)')
    if proc.returncode or any(not stack_message.fullmatch(line)
                              for line in proc.stderr.splitlines() if line.strip()):
        raise RuntimeError(proc.stderr or f'PARI exited with status {proc.returncode}')
    lines = proc.stdout.strip().splitlines()
    if not lines or lines[-1] != 'DONE':
        raise ValueError('PARI did not complete the run')
    rows = [json.loads(line) for line in lines[:-1]]
    if [row[0] for row in rows] != candidates:
        raise ValueError('Missing or unexpected coefficient in PARI output')
    return rows


def solve(gp, candidates):
    program = ('M='+str(candidates)+';\n'
               'for(i=1,#M,m=M[i]; print([m,thue(thueinit(x^3+m,1),114)]));')
    return pari_rows(gp,program,candidates)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=1)
    parser.add_argument('--last',type=int,default=1000)
    parser.add_argument('--gp',default='gp')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    if args.first < 1 or args.last < args.first:
        parser.error('The bounds must form a positive interval.')
    local = {q:local_coefficients(q) for q in MODULI}
    candidates = [m for m in range(max(2,args.first),args.last+1) if eligible(m,local)]
    if args.first == 1 and two_cubes(TARGET) is not None:
        raise ValueError('The reducible case m=1 would have a solution.')
    rows = solve(args.gp,candidates)
    points = []
    integers = []
    for m, pairs in rows:
        for z, u in pairs:
            if z**3+m*u**3 != TARGET:
                raise ValueError(f'Invalid Thue solution {(m,z,u)}')
            points.append([m,z,u])
            pair = two_cubes(TARGET-z**3)
            if pair is not None:
                x,y=pair
                assert x**3+y**3+z**3==TARGET
                integers.append([x,y,z])
    result = dict(first=args.first,last=args.last,thue_equations=len(rows),
                  residual_solutions=points,representations=integers)
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(f'{len(rows)} Thue equations, {len(points)} integer residual solutions, '
          f'{len(integers)} representations.')
    for triple in integers:
        print(triple)
    if integers:
        sys.exit(2)


if __name__ == '__main__':
    main()
