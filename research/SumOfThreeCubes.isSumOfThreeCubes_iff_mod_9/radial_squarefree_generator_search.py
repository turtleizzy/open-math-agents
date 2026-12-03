"""Finite squarefree-generator test for any fixed level. Use --gp to locate PARI.

The output includes every possible passing generator. For each one, all integral
marks on its plane are computed directly, up to swapping the first two entries.
"""
import argparse
from fractions import Fraction
from math import gcd, isqrt, lcm
from sympy import divisors, factorint

from radial_prime_generator_search import (contact_one_slopes, contact_two_slopes,
    flex_generators, integer_plane_points, signed_divisors)
from radial_third_search import cube_root, square_root_divisor
from radial_fixed_denominator_search import candidates as fixed_denominator_candidates
from radial_integral_membership import integral_indices


def positive_squarefree_divisors(value, avoid, exact_exponent=False):
    radical = 1
    for prime, exponent in factorint(abs(value)).items():
        if avoid % prime and (not exact_exponent or exponent == 1):
            radical *= int(prime)
    return divisors(radical)


def reconstruct(target, s, w, denominator):
    z3 = (4*target - s**3 - 3*s*w*w)/4
    znum, zden = cube_root(z3.numerator), cube_root(z3.denominator)
    if znum is None or zden is None:
        return None
    z = Fraction(znum,zden)
    x,y = (s+w)/2,(s-w)/2
    if lcm(x.denominator,y.denominator,z.denominator) != denominator:
        return None
    i_over_j = z/s
    j,i = i_over_j.denominator,i_over_j.numerator
    return (denominator,(x,y,z),(j,i),list(integer_plane_points(target,j,i)))


def pure_nonmarked(target,r,e):
    a,b = r.numerator,r.denominator
    if e*target % b:
        return
    for w in divisors(square_root_divisor((e*target//b)*(b-a))):
        s = target*(1-r)/(w*w)
        row = reconstruct(target,s,Fraction(w),e)
        if row is not None:
            yield row


def mixed(target,r,e):
    scaled = target*e**3
    constraint = scaled*(1-r)
    if constraint.denominator != 1:
        return
    product = constraint.numerator
    for g in divisors(gcd(4*abs(scaled),abs(product))):
        for w in divisors(square_root_divisor(product//g)):
            j0 = product//(g*w*w)
            for h in signed_divisors(scaled):
                if h==g:
                    continue
                right = 4*scaled*(h**3-g**3)
                coeff = 3*g*h*j0
                if right % coeff:
                    continue
                square = (h*w)**2 - right//coeff
                if square<=0:
                    continue
                root = isqrt(square)
                if root*root!=square or root%g:
                    continue
                for f in positive_squarefree_divisors(root//g,6*scaled*w):
                    if f==1 or (root//(g*f))%e:
                        continue
                    row = reconstruct(target,Fraction(g*j0*f*f,e),Fraction(w,f*e),f*e)
                    if row is not None:
                        yield row


def good_candidates(target,gp,allow_three=True):
    if target==0:
        raise ValueError('the target must be nonzero')
    for _,d,point,plane,marks in flex_generators(target,squarefree=True):
        yield (d,point,plane,marks)
    first = contact_one_slopes(target,gp) if allow_three else set()
    second = set(contact_two_slopes(target))
    seen = set()
    for r in sorted(first | second):
        a,b = r.numerator,r.denominator
        if a in (0,b) or b+2*a==0:
            continue
        old_first = 1
        for prime,exponent in factorint(b).items():
            if (6*target)%prime:
                old_first *= prime**exponent
        if any(v>1 for v in factorint(old_first).values()):
            continue
        if old_first==1 and r not in second or old_first>1 and r not in first:
            continue
        for old_second in positive_squarefree_divisors(b-a,6*target,True):
            e = old_first*old_second
            if e==1:
                continue
            if old_second>1 and (3*target**2)%(b+2*a):
                continue
            for branch in (pure_nonmarked(target,r,e),mixed(target,r,e)):
                for row in branch:
                    key = row[1]
                    if key not in seen:
                        seen.add(key)
                        yield row


def candidates(target,gp,good_only=False):
    """Add the finitely many old prime factors dividing 6n by scalar dilation."""
    bad_parts = [1] if good_only else positive_squarefree_divisors(target*6,1)
    seen = set()
    factors = factorint(abs(target))
    allow_three = any(e>=3 for e in factors.values())
    forbidden_divisors = {int(p) for p,e in factors.items() if p>3 and e in (1,2) and p%3==1 and pow(2,(int(p)-1)//3,int(p))!=1}
    for bad in bad_parts:
        if not allow_three and gcd(bad,6)>1:
            continue
        if any(bad%p==0 for p in forbidden_divisors):
            continue
        if bad%2==0 and (target%4==2 or target%8==4):
            continue
        if bad%3==0 and (target%9 in (2,3,4,5,6,7) or target%9==0 and target%27):
            continue
        if bad>1:
            for row in fixed_denominator_candidates(target,bad):
                if row[1] not in seen:
                    seen.add(row[1]); yield row
        for d,point,plane,_ in good_candidates(target*bad**3,gp,allow_three):
            original=tuple(x/bad for x in point)
            if original in seen or lcm(*(x.denominator for x in original))!=bad*d:
                continue
            seen.add(original)
            yield bad*d,original,plane,list(integer_plane_points(target,*plane))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=int)
    parser.add_argument('--gp',default='gp')
    parser.add_argument('--good-only',action='store_true',help='require the denominator to be coprime to 6n')
    args=parser.parse_args()
    count=passed=0
    for d,point,plane,marks in candidates(args.target,args.gp,args.good_only):
        count+=1
        indices=integral_indices(args.target,point,plane,marks)
        if indices:
            passed+=1
        print(f'd={d} H={tuple(map(str,point))} (J,I)={plane} integer points={marks} multiples={indices}')
    print(f'{count} candidates, {passed} nontorsion generators with an integral multiple')
