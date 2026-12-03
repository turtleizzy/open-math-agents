"""Enumerate possible prime generators and integer points on their radial flex planes.

Candidates satisfy necessary local and global tests. An integer plane point is an
integer representation in its own right; it need not be a multiple of the candidate.
"""

import argparse
from ast import literal_eval
from fractions import Fraction
from math import gcd, isqrt, lcm
import subprocess

from sympy import divisors, factorint
from radial_third_search import cube_root, square_root_divisor


def contact_one_slopes(target, gp):
    # Negating both Thue variables changes the sign of the value but preserves
    # their ratio, so solving each positive right-hand side suffices.
    program = (
        '{ scan() = my(t=thueinit(x^3-3*x-1,1),v); '
        f'fordiv({3*target**2},d,v=thue(t,d); '
        'for(j=1,#v,if(v[j][2] && gcd(v[j][1],v[j][2])==1,print(v[j])))); }\n'
        'iferr(scan(),e,print(e);quit(1));quit(0);\n'
    )
    result = subprocess.run([gp, '-fq'], input=program, capture_output=True,
                            text=True, check=True)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    return {Fraction(*literal_eval(row)) for row in result.stdout.splitlines()}


def contact_two_slopes(target):
    modulus = 3*target**2
    for b in divisors(abs(target)):
        for absolute in divisors(modulus):
            for pole in (-absolute, absolute):
                if (pole-b) % 2 == 0:
                    a = (pole-b)//2
                    if gcd(a, b) == 1:
                        yield Fraction(a,b)


def integer_plane_points(target, j, i):
    """Solve h times a quadratic equals target by enumerating all signed h."""
    for absolute in divisors(abs(target)):
        for h in (-absolute, absolute):
            s, z = j*h, i*h
            numerator = 4*(target-z**3)-s**3
            if numerator % (3*s):
                continue
            square = numerator//(3*s)
            if square < 0 or isqrt(square)**2 != square:
                continue
            w = isqrt(square)
            if (s+w) % 2 == 0:
                yield ((s+w)//2, (s-w)//2, z)


def generators(target, gp):
    if not target:
        raise ValueError('the target must be nonzero')
    slopes = [contact_one_slopes(target, gp), set(contact_two_slopes(target))]
    for contact, candidates in enumerate(slopes, 1):
        for r in sorted(candidates):
            a, b = r.numerator, r.denominator
            if a in (0,b) or b+2*a == 0:
                continue
            possible_primes = factorint(b if contact == 1 else abs(b-a))
            for prime in possible_primes:
                p = int(prime)
                if 6*target % p == 0 or p*target % b:
                    continue
                if contact == 1 and b % p**2 == 0:
                    continue
                if contact == 2 and (b-a) % (p*p) == 0:
                    continue
                for c in divisors(square_root_divisor((p*target//b)*(b-a))):
                    # Swapping x,y changes the sign of c and preserves the subgroup.
                    if (contact == 1 and c % p == 0) or (contact == 2 and (c % p or c % (p*p) == 0)):
                        continue
                    s = target*(1-r)/(c*c)
                    z3 = (4*target-s**3-3*s*c*c)/4
                    znum, zden = cube_root(z3.numerator), cube_root(z3.denominator)
                    if znum is None or zden is None:
                        continue
                    z = Fraction(znum,zden)
                    x, y = (s+c)/2, (s-c)/2
                    if lcm(x.denominator, y.denominator, z.denominator) != p:
                        continue
                    ratio = z/s
                    j, i = ratio.denominator, ratio.numerator
                    yield (contact,p,(x,y,z),(j,i),list(integer_plane_points(target,j,i)))


def signed_divisors(value):
    for divisor in divisors(abs(value)):
        yield divisor
        yield -divisor


def flex_generators(target, squarefree=False):
    """Enumerate the marked-flex branch with a non-2-torsion integral mark."""
    seen = set()
    for g in divisors(4 * abs(target)):
        for h in signed_divisors(target):
            if h == g:
                continue
            numerator = 4 * target * (h**3-g**3)
            if numerator % (3*g*h):
                continue
            product = numerator // (3*g*h)
            for j_zero in signed_divisors(product):
                for left in signed_divisors(product // j_zero):
                    right = product // (j_zero*left)
                    if right <= left or (right-left) % (2*g) or (right+left) % (2*h):
                        continue
                    w = (right+left) // (2*h)
                    if w <= 0:
                        continue
                    primes = factorint((right-left) // (2*g))
                    if squarefree:
                        radical = 1
                        for prime in primes:
                            if (6*target*w) % prime:
                                radical *= prime
                        values = (v for v in divisors(radical) if v>1)
                    else:
                        values = primes
                    for p in values:
                        p = int(p)
                        if (6*target*w) % p == 0:
                            continue
                        j = j_zero*p*p
                        s = g*j
                        four_z3 = 4*target-s**3-3*g*j_zero*w*w
                        if four_z3 % 4:
                            continue
                        z = cube_root(four_z3//4)
                        if z is None or gcd(s,z) != g or (s,w,p,z) in seen:
                            continue
                        seen.add((s,w,p,z))
                        x, y = (s+Fraction(w,p))/2, (s-Fraction(w,p))/2
                        if lcm(x.denominator,y.denominator) != p:
                            continue
                        i = z // g
                        if j<0:
                            j,i=-j,-i
                        marks = list(integer_plane_points(target,j,i))
                        if any(mark[0] != mark[1] for mark in marks):
                            yield ('marked flex',p,(x,y,Fraction(z)),(j,i),marks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=int)
    parser.add_argument('--gp',default='gp',help='PARI/GP executable')
    parser.add_argument('--contact-only',action='store_true',help='skip the signed-factor search at the marked flex')
    args = parser.parse_args()
    count = 0
    branches = [generators(args.target,args.gp)]
    if not args.contact_only:
        branches.append(flex_generators(args.target))
    for branch in branches:
        for contact,p,point,plane,integers in branch:
            count += 1
            print(f'contact={contact} p={p} H={tuple(map(str,point))} (J,I)={plane} integer points={integers}')
    print(f'{count} candidates before testing elliptic subgroup membership')
