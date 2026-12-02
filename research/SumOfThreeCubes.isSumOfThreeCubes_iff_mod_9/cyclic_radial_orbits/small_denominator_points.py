"""Certified list reduction for the other denominator-three and denominator-two points.

The final cubic Thue equation is solved in first_point_thue.gp. This calculation
uses the matrix and lattice arguments in README.md and exact integer arithmetic.
"""
from collections import defaultdict
from functools import cache
from itertools import chain, product
from math import prod

from sympy import divisors, factorint, sqrt_mod

from known_points import initial_divisors
from verify import basis


def local_square_roots(P, D, prime, exponent):
    modulus = prime**exponent
    v, w = basis(*P)
    square_roots = defaultdict(list)
    for z in range(modulus):
        square_roots[z*z % modulus].append(z)
    cubes = {z**3 % modulus for z in range(modulus) if z % prime}

    @cache
    def val(z):
        if z == 0:
            return exponent
        i = 0
        while z % prime == 0:
            z //= prime
            i += 1
        return i

    max_exp = val(114*D**3)//2
    allowed = set()
    charts = chain(((t,1) for t in range(modulus)), ((1,t) for t in range(0,modulus,prime)))
    for x,y in charts:
        h = tuple((s*x+t*y) % modulus for s,t in zip(v,w))
        if prime == 2 and any(t % 2 == 0 for t in h):
            continue
        if prime % 3 == 2 and any(val(t) % 2 and val(t) < exponent for t in h):
            continue
        if prime == 3 and {1,2} <= {t % 3 for t in h}:
            continue
        a,b,c = h
        delta = 3*(4*a**3*b**3-(c**3-a**3-b**3)**2) % modulus
        for d in square_roots[delta]:
            if val(d) > max_exp + sum(val(t) for t in h) + int(prime == 3):
                continue
            if d not in allowed:
                allowed.update(d*t % modulus for t in cubes)
    return allowed


# Exact arithmetic in Z[ω], with ω²+ω+1=0.
def multiply(x, y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c-b*d


def conjugate(x):
    a,b = x
    return a-b, -b


def norm(x):
    a,b = x
    return a*a-a*b+b*b


def power(a, e):
    value = (1,0)
    for _ in range(e):
        value = multiply(value, a)
    return value


@cache
def split_factor(p):
    root = (-1+int(sqrt_mod(-3,p))) * pow(2,-1,p) % p
    a,b = (p,0), (root,-1)
    while norm(b):
        z = multiply(a,conjugate(b))
        den = norm(b)
        quotient = tuple((2*t+den)//(2*den) for t in z)
        u,v = multiply(quotient,b)
        a,b = b, (a[0]-u,a[1]-v)
    assert norm(a) == p
    return a


def forms(r):
    possibilities = [(1,0)]
    for p,e in factorint(r).items():
        if p == 3:
            choices = [power((1,-1),e)]
        elif p % 3 == 2:
            if e % 2:
                return set()
            choices = [(p**(e//2),0)]
        else:
            z = split_factor(p)
            choices = [multiply(power(z,j),power(conjugate(z),e-j)) for j in range(e+1)]
        possibilities = [multiply(x,y) for x,y in product(possibilities,choices)]
    units = [(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]
    result = set()
    for x,u in product(possibilities,units):
        b,v = multiply(x,u)
        a = -v//3
        if v % 3 == 0 and a >= 0 and 2*b+3*a >= 0:
            assert b*b+3*a*b+9*a*a == r
            result.add((a,b))
    return result


@cache
def polars(P, q, m):
    n = sum(t**3 for t in P) % m
    z = set()
    for Y in product(range(m),repeat=3):
        if sum(t**3 for t in Y) % m != n:
            continue
        Z = tuple(-x-y for x,y in zip(P,Y))
        if sum(t**3 for t in Z) % m != n or not any(t % q for t in Y) or not any(t % q for t in Z):
            continue
        z.add(3*sum(x*x*y for x,y in zip(P,Y)) % m)
    return z


@cache
def passes_polar(P, a, b, scale, q, m):
    n = sum(t**3 for t in P)//scale
    target_polars = polars(P,q,m)
    for x,y in product(range(m),repeat=2):
        if x % q == 0 and y % q == 0:
            continue
        value = a*(x**3-3*x*y*y+y**3)+b*(x*x*y-x*y*y)
        if (value-n) % m:
            continue
        derivative = (-y*(3*a*x*x+2*b*x*y-(3*a+b)*y*y)
                      +(x-y)*(b*x*x-2*(3*a+b)*x*y+3*a*y*y))
        if scale*derivative % m in target_polars:
            return True
    return False


def scan(P, D):
    ds = initial_divisors(P,D)
    powers = [(2,7),(3,9),(5,3),(7,3),(11,2),(13,3),(17,2),(19,3),(23,2),
              (31,2),(37,2),(43,2),(61,1),(67,1),(73,1),(79,1)]
    for q,e in powers:
        allowed = local_square_roots(P,D,q,e)
        ds = [d for d in ds if d % q**e in allowed]
    n = 114*D**3
    upper_index = prod(p**(e//2) for p,e in factorint(n).items())
    indices = [N for N in divisors(upper_index) if all(D % q == 0 for q in factorint(N))
               and (N % 3 or n % (3*N*N) == 0)]
    survivors = []
    for d in ds:
        factors = factorint(d)
        if any(p % 3 == 2 and D % p for p in factors):
            continue
        for N in indices:
            if d % N:
                continue
            e = factors.get(3,0)
            scale = N*N*(3 if N % 3 == 0 or e == 1 else 1)
            if N % 3 == 0 and e == 1:
                continue
            if (3*d*N**3) % (scale*scale) or n % scale:
                continue
            r = 3*d*N**3//(scale*scale)
            ramified = factorint(r)
            for a,b in forms(r):
                # When v_3(d)>1 the saturated cubic is primitive at three.
                # For the possible N=1,3, the enforced scale already accounts
                # for every possible factor 3 of the stable cubic's content.
                if e > 1 and a % 3 == 0 and b % 3 == 0:
                    continue
                if any(q % 3 == 1 and n % q and a % q and
                       pow((n//scale)*pow(a,-1,q)%q, (q-1)//3, q) != 1 for q in ramified):
                    continue
                for q,m in [(2,8),(3,9),(5,5),(7,7),(11,11),(13,13),(17,17),(19,19),(23,23),
                            (29,29),(31,31),(37,37),(43,43)]:
                    if not passes_polar(P,a % m,b % m,scale,q,m):
                        break
                else:
                    survivors.append((d,N,scale,r,a,b))
    return len(ds), survivors


if __name__ == '__main__':
    for P,D,expected in [((-2555,-1026,2609),3,(244,[(20000901,1,3,6666967,6,2573)])),
                         ((-55648340,-14232281,55956937),2,(48,[]))]:
        result = scan(P,D)
        print(P,D,result)
        assert result == expected
