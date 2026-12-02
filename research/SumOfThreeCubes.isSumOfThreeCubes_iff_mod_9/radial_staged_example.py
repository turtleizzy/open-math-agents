"""Reproduce an exact fixed-target tripling and its boundary reductions."""

from fractions import Fraction as Q
from math import isqrt, lcm, prod

from sympy import Poly, expand, symbols


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def chord_sum(left, right, slope):
    x, y = left
    result_x = slope**2 - x - right[0]
    return result_x, slope * (x - result_x) - y


def check():
    n = 20
    t = symbols("t")
    point = (-2, 3, 1)
    direction = (t, 1, -4*t - 9)
    assert expand(sum(c*c*v for c, v in zip(point, direction))) == 0
    g = expand(sum(v**3 for v in direction))
    polar = sum(c*v*v for c, v in zip(point, direction))
    a, b, c = (expand(z*g - 3*polar*v) for z, v in zip(point, direction))
    assert expand(a**3 + b**3 + c**3 - n*g**3) == 0
    f, den = n*g**3 - (a+b)*(a-b)**2, n*g**3
    norm = Poly(den**3 + 3*f*den**2 - f**3, t).primitive()[1]
    assert norm.degree() == 27 and norm.gcd(norm.diff()).degree() == 0

    h = tuple(Q(value.subs(t, Q(-3, 2)) / g.subs(t, Q(-3, 2))) for value in (a, b, c))
    q = 47
    assert h == tuple(Q(value, q) for value in (-148, 177, -61))
    s, w, z = h[0]+h[1], h[0]-h[1], h[2]
    ratio = z/s
    x, y = 12*n/s, 36*n*w/s
    mordell_b = -432*n*n*(1+4*ratio**3)
    assert y*y == x**3 + mordell_b
    twice = chord_sum((x, y), (x, y), 3*x*x/(2*y))
    third_x, third_y = chord_sum((x, y), twice, (twice[1]-y)/(twice[0]-x))
    s3, w3 = 12*n/third_x, third_y/(3*third_x)
    top = ((s3+w3)/2, (s3-w3)/2, ratio*s3)
    assert sum(v**3 for v in top) == n

    r = 1 - s*w*w/n
    dr = 1 + 3*r - r**3
    assert s3 == s*3*r*r/dr
    assert w3 == w*(2*r+1)*(r**3+6*r+2)/(3*r*dr)
    d = lcm(*(v.denominator for v in top))
    primes = (3, 41, 47, 613, 1511, 4813, 24606929377)
    assert tuple(sorted(set(primes))) == primes and all(map(is_prime, primes))
    assert d == prod(primes)
    p = primes[-1]
    assert p % 9 == 1 and s3.denominator % p == 0
    assert s3.denominator % q != 0 and top[2].denominator % q != 0
    assert w3.denominator % q == 0
    t_mod_p = -3*pow(2, -1, p) % p
    assert norm.eval(t_mod_p) % p == 0 and norm.diff().eval(t_mod_p) % p != 0
    print(f"target {n}, initial denominator {q}, tripled denominator {d}")
    print(f"distinct prime factors {primes}, largest nonidentity pole {p}")


if __name__ == "__main__":
    check()
