"""Search signed primitive ratios using exact continued fractions, through a prescribed scale."""
import argparse
from functools import cache
from math import gcd
from sympy import primerange


@cache
def eligible_modulus(modulus):
    cubes = {v**3 % modulus for v in range(modulus)}
    units = {u**3 % modulus for u in range(modulus) if gcd(u,gcd(114,modulus)) == 1}
    return {m for m in range(modulus) if any((114-m*u)%modulus in cubes for u in units)}


def directions(first, last):
    moduli = (7,13,19,27,37,63,73,109,127,181,271,361,8,49)
    sieve = sorted(((m,eligible_modulus(m)) for m in moduli), key=lambda row:len(row[1])/row[0])
    forbidden = [p for p in primerange(7,401) if p%3==1 and 114%p and pow(114,(p-1)//3,p)!=1]
    for a in range(first+1,last+1):
        if a%3 == 0:
            continue
        for b in range(a-3*((2*a-1)//3),a+1,3):
            c = a**3+b**3
            if any(c%m not in allowed for m,allowed in sieve):
                continue
            if gcd(a,b)==1 and all(c%p for p in forbidden):
                yield a,b,c


def cbrt(value):
    if value < 0:
        upper = cbrt(-value)
        return -upper if upper**3 == -value else -upper-1
    if value < 2:
        return value
    upper = 1 << ((value.bit_length()+2)//3)
    while True:
        lower = (2*upper + value//(upper*upper))//3
        if lower >= upper:
            return upper
        upper = lower


def scan(c, target, bound):
    base = cbrt(c)
    roots = set()
    direct_limit = min(bound, max((2*(abs(target)+1))//(base*base)+1, cbrt(abs(target)//c)+1))
    for u in range(1,direct_limit+1):
        for n in (target,-target):
            v = cbrt(c*u**3+n)
            if v**3-c*u**3==n:
                roots.add((v,u))
    if base**3==c:
        # Consecutive cubes around (base*u)^3 are separated by at least u^2.
        for u in range(direct_limit+1,min(bound,abs(target)+1)+1):
            for n in (target,-target):
                v=cbrt(c*u**3+n)
                if v**3-c*u**3==n: roots.add((v,u))
        return roots
    resolution=c*bound**3
    x,y=cbrt(c*resolution**3),resolution
    older_p,old_p,older_q,old_q=0,1,1,0
    while y:
        a,r=divmod(x,y)
        if direct_limit<old_q<=bound and base*base*old_q<=(abs(target)+1)*(a+2):
            if abs(old_p**3-c*old_q**3)==abs(target): roots.add((old_p,old_q))
        p,q=a*old_p+older_p,a*old_q+older_q
        if q>bound:break
        x,y=y,r
        older_p,old_p,older_q,old_q=old_p,p,old_q,q
    if not y and direct_limit<old_q<=bound and abs(old_p**3-c*old_q**3)==abs(target):
        roots.add((old_p,old_q))
    return roots


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=250, help="exclusive lower bound on the primitive ratio height")
    parser.add_argument("--height", type=int, default=6000)
    parser.add_argument("--digits", type=int, default=100)
    args = parser.parse_args()
    if min(args.digits,args.start)<0 or args.height<=args.start:
        parser.error("invalid height or number of digits")
    bound = 10**args.digits
    controls = ((5,13,22),(17,19,49),(133,1,5),(1000300,100,10001),
                (999700,100,9999),(1000140000,150,150007))
    for c,u,v in controls:
        n = abs(c*u**3-v**3)
        if u<=bound:
            assert gcd(v,u)==1 and (v,u) in scan(c,n,bound), (c,u,v)
    count = 0
    for a,b,c in directions(args.start,args.height):
        for v,u in scan(c,114,bound):
            sign = 1 if c*u**3-v**3==114 else -1
            xyz = (sign*a*u,sign*b*u,-sign*v)
            assert sum(k**3 for k in xyz)==114
            print(f"Representation of 114: {xyz}", flush=True)
            return
        count += 1
    print(f"Excluded {args.start} < primitive ratio height ≤ {args.height}, "
          f"scale ≤ 10^{args.digits}. Tested {count} coefficients after local sieving.")


if __name__ == "__main__":
    main()
