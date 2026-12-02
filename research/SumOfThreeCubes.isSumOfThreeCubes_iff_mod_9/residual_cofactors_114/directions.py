"""Check all primitive ratios x:y through the requested height at every scale."""
import argparse
import json
from math import gcd, prod
from pathlib import Path

from sympy import factorint

from verify import TARGET, MODULI, eligible, local_coefficients, pari_rows, solve


def coefficients(height):
    moduli = sorted(set(MODULI) | {37, 63, 109, 127, 181, 271})
    local = {q: local_coefficients(q) for q in moduli}
    result = {}
    directions = 0
    for a in range(1, height + 1):
        for b in range(-a, a + 1):
            if gcd(a, b) != 1:
                continue
            c = a**3 + b**3
            if not c:
                # These would give z^3 = 114.
                continue
            directions += 1
            if any(c % q not in residues for q, residues in local.items()):
                continue
            factors = factorint(c)
            m = prod(p**(e % 3) for p, e in factors.items())
            s = prod(p**(e // 3) for p, e in factors.items())
            assert c == m*s**3
            if not eligible(m, local):
                continue
            # A prime in s forces z^3 = 114 mod p^3.
            if any(TARGET % p == 0 or
                   (p % 3 == 1 and pow(TARGET, (p-1)//3, p) != 1)
                   for p, e in factors.items() if e >= 3):
                continue
            result.setdefault(m, []).append((a,b,s))
    return directions, result


def field_survivors(gp, candidates):
    folder = Path(__file__).resolve().parent
    program = '\n'.join([
        (folder.parent/'cube_fiber_114'/'covers.gp').read_text(),
        (folder/'fixed_field.gp').read_text(),
        'M='+str(candidates)+';',
        'for(i=1,#M,print(fieldRow(M[i])));',
    ])
    rows = pari_rows(gp,program,candidates)
    for m, total, supported, survivors in rows:
        if not 0 <= survivors <= supported <= total:
            raise ValueError(f'Invalid descent counts for {m}')
    return [m for m, _, _, survivors in rows if survivors]


def main():
    options = argparse.ArgumentParser(description=__doc__)
    options.add_argument('--height', type=int, default=100)
    options.add_argument('--gp', default='gp')
    options.add_argument('--fixed-field', action='store_true',
                         help='Eliminate coefficients in the certified cubic field before the Thue computations.')
    options.add_argument('--output', type=Path)
    args = options.parse_args()
    if args.height < 1:
        options.error('The height must be positive.')
    total, ratios = coefficients(args.height)
    if 1 in ratios:
        raise ValueError('The reducible coefficient passed the local tests.')
    candidates = sorted(ratios)
    if args.fixed_field:
        candidates = field_survivors(args.gp,candidates)
    equations = solve(args.gp, candidates)
    residual_solutions = []
    found = []
    for m, pairs in equations:
        for z, u in pairs:
            assert z**3 + m*u**3 == TARGET
            residual_solutions.append([m,z,u])
            for a, b, s in ratios[m]:
                if u % s == 0:
                    g = u//s
                    x, y = g*a, g*b
                    assert x**3+y**3+z**3 == TARGET
                    found.append([x,y,z])
    result = dict(height=args.height, directions=total, thue_equations=len(equations),
                  residual_solutions=residual_solutions, representations=found)
    if args.fixed_field:
        result['after_congruences'] = len(ratios)
        result['excluded_by_fixed_field'] = len(ratios)-len(equations)
    print(json.dumps(result))
    if args.output:
        args.output.write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    main()
