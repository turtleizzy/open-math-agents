"""Check the output of Dec27MxSurvey.cpp with unbounded integer arithmetic."""

from math import gcd
from sys import stdin


def norm(x, y):
    return x*x - x*y + y*y


def verify():
    rows = set()
    assert next(stdin).split() == "n d e a b i j y p q".split()
    for line in stdin:
        n, d, e, a, b, i, j, y, p, q = map(int, line.split())
        assert 1 <= n <= 20000 and n % 9 not in (4, 5) and n not in rows
        rows.add(n)
        h = norm(i, j)
        assert d == h*e and 0 < d <= 13000**2
        assert e == norm(a, b) and e > 1
        A, C = a**3 + b**3 - 3*a*b*b, 3*a*b*(a-b)
        assert (p, q) == (A*i-C*j, C*i+(A-C)*j)
        assert y**3 + h*(p+q) == n
        assert gcd(p*q*(p+q), e) == 1
        assert p**3 + (e*y)**3 + q**3 == n*e**3
        assert norm(p, q) == d*e**2
        k, w = h*(-p-e*y), d-y*y
        assert w**3 - (n+3*k)*y**3 - 3*(n+2*k)*w*y == n*n+3*n*k+3*k*k
        assert e*gcd(k, d) == d
    gap = [n for n in range(1, 20001) if n % 9 not in (4, 5) and n not in rows]
    print(len(rows), "verified")
    print(len(gap), "unfilled", gap)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without optimization to enable assertions.")
    verify()
