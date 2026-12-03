"""Every exact-d source on a radial flex plane containing an integer mark."""
import argparse
from fractions import Fraction
from math import gcd,lcm
from sympy import divisors
from radial_third_search import cube_root
from radial_prime_generator_search import signed_divisors,integer_plane_points
from radial_integral_membership import integral_indices


def candidates(target,d):
    if not target or d<2:
        raise ValueError('target must be nonzero and denominator at least two')
    seen=set()
    for g in divisors(4*abs(target)*d**3):
        for h in signed_divisors(target):
            rhs=4*target*((d*h)**3-g**3)
            if not rhs or rhs%(3*g*h):
                continue
            product=rhs//(3*g*h)
            for j in signed_divisors(product):
                rem=product//j
                for left in signed_divisors(rem):
                    right=rem//left
                    if right<left or (right-left)%(2*g) or (right+left)%(2*h):
                        continue
                    w=(right+left)//(2*h)
                    v=(right-left)//(2*g)
                    sq=j*h
                    if w<=0 or (sq+v)%2:
                        continue
                    z3=4*target-sq**3-3*sq*v*v
                    if z3%4:
                        continue
                    zq=cube_root(z3//4)
                    if zq is None or zq%h:
                        continue
                    i=zq//h
                    if gcd(i,j)!=1:
                        continue
                    x,y,z=Fraction(g*j+w,2*d),Fraction(g*j-w,2*d),Fraction(g*i,d)
                    if lcm(x.denominator,y.denominator,z.denominator)!=d or (x,y,z) in seen:
                        continue
                    assert x**3+y**3+z**3==target
                    seen.add((x,y,z))
                    plane=(j,i) if j>0 else (-j,-i)
                    yield d,(x,y,z),plane,list(integer_plane_points(target,*plane))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=int)
    parser.add_argument('denominator',type=int)
    args=parser.parse_args()
    total=0
    for d,point,plane,marks in candidates(args.target,args.denominator):
        total+=1
        indices=integral_indices(args.target,point,plane,marks)
        print(f'H={tuple(map(str,point))} (J,I)={plane} integral marks={marks} multiples={indices}')
    print(f'{total} planes and sources with a common integer mark, up to swapping the first pair')
