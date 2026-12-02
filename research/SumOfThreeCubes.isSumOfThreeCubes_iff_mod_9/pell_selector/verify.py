"""Check saturation and all index divisors for the cubic pair-sum family."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import json

X, Y, B = 313, 5005, -432*114**2


def division_value(n, modulus):
    """Evaluate ψ_n(P) without dividing by 2y, including primes dividing y."""
    alpha_fourth = pow(2*Y,4,modulus)

    @lru_cache(None)
    def normalized(k):
        # ψ_k for odd k and ψ_k/(2y) for even k.
        if k < 5:
            return (0,1,1,3*X**4+12*B*X,2*(X**6+20*B*X**3-8*B**2))[k]%modulus
        half = k//2
        if k%2:
            left = normalized(half+2)*normalized(half)**3
            right = normalized(half-1)*normalized(half+1)**3
            if half%2:
                return (left-alpha_fourth*right)%modulus
            return (alpha_fourth*left-right)%modulus
        difference = (normalized(half+2)*normalized(half-1)**2
                      - normalized(half-2)*normalized(half+1)**2)
        return normalized(half)*difference%modulus

    return normalized(n)*(2*Y if n%2==0 else 1)%modulus


def check_generator():
    points = []
    for a in range(1,2188):
        for v in range(1,47):
            square = a**3-87723*v**6
            if square>=0 and gcd(a,v)==1 and isqrt(square)**2==square:
                points.append((a,v,isqrt(square)))
    assert points==[(313,2,5005)]


def main():
    check_generator()
    stages = json.loads(Path(__file__).with_name('indices.json').read_text())
    index_divisor = 6
    used = set()
    counts = []
    for stage in stages:
        new_factor = 1
        for q,r in stage:
            assert q not in used and q%3==1 and gcd(q,114)==1
            assert all(q%i for i in range(2,isqrt(q)+1))
            assert pow(114,(q-1)//3,q)!=1
            assert index_divisor%r==0 and r%q!=0
            assert division_value(r,q)==0
            phi = X*division_value(r,q)**2-division_value(r-1,q)*division_value(r+1,q)
            assert phi%q != 0
            h = 1
            while division_value(r,q**(h+1)) == 0:
                h += 1
            needed = (-h)%3
            assert needed
            new_factor *= q**needed
            used.add(q)
        counts.append(len(stage))
        index_divisor *= new_factor
    assert counts == [2,52,353,332,109,22,1,1]
    assert 10**7694 <= index_divisor < 10**7695
    print('Verified',len(used),'forced primes and a 7695-digit index divisor.')


if __name__=='__main__':
    main()
