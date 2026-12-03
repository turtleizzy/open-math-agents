"""All rational nontorsion halves of integral radial marks on a given level."""
import argparse
from fractions import Fraction
from math import gcd, lcm
from sympy import divisors, factorint
from radial_third_search import cube_root, square_root_divisor
from radial_integral_membership import short_point, add


def cube_divisor_root(value):
    root=1
    for prime,exponent in factorint(abs(value)).items():
        root*=int(prime)**(exponent//3)
    return root


def integral_halves(target):
    if not target:
        raise ValueError('the target must be nonzero')
    for b in divisors(abs(target)):
        for absolute in divisors(cube_divisor_root(9*target//b)):
            for pole in (-absolute,absolute):
                if (pole-b)%2:
                    continue
                a=(pole-b)//2
                if a in (0,b) or gcd(a,b)!=1:
                    continue
                f=a*a+4*a*b+b*b
                value=target*f*f
                if value%(b*pole**3):
                    continue
                product=value//(b*pole**3)
                r=Fraction(a,b)
                scale=(1-r)/(1+2*r)
                difference=(r*r+4*r+1)/((r-1)*(2*r+1))
                for w in divisors(square_root_divisor(product)):
                    s=product//(w*w)
                    if (s+w)%2:
                        continue
                    cube=4*target-s**3-3*s*w*w
                    if cube%4:
                        continue
                    z=cube_root(cube//4)
                    if z is None:
                        continue
                    mark=((s+w)//2,(s-w)//2,z)
                    old_s,old_w=s/scale,w/difference
                    source=((old_s+old_w)/2,(old_s-old_w)/2,z/scale)
                    if sum(x**3 for x in source)!=target:
                        continue
                    j=Fraction(z,s).denominator
                    h=short_point(target,j,source);q=short_point(target,j,mark)
                    if add(h,h)!=q:
                        raise ArithmeticError('the constructed half failed doubling')
                    p=None
                    for _ in range(12):
                        p=add(p,h)
                        if p is None:
                            break
                    if p is not None:
                        yield source,mark,lcm(*(x.denominator for x in source))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('target',type=int)
    args=parser.parse_args()
    count=0
    for point,mark,d in integral_halves(args.target):
        count+=1
        print(f'd={d} H={tuple(map(str,point))} 2H={mark}')
    print(f'{count} non-torsion halves, up to swapping the first two coordinates')
