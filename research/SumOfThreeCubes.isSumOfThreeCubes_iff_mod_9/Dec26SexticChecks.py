"""Finite cases in the construction at odd primes. Uses only Python integers."""
from math import isqrt


def primes_through(limit):
    return (p for p in range(5, limit + 1)
            if all(p % q for q in range(2, isqrt(p) + 1)))


def conic(n, u):
    return u**6 - 20*n*u**3 - 8*n*n - 4*(n - u**3)**3


def exceptions(p):
    residues = {t*t % p for t in range(1, p)}
    return {n for n in range(p)
            if not any((n-u**3) % p and conic(n, u) % p in residues
                       for u in range(1, p))}


def test(p, n, u, g, h):
    m = p*p
    k = (g*g + 3*h*h*pow(4, -1, m)) % m
    a = (n*(k*k - 1) - u**3*(g-1))*pow(u*h, -1, m) % m
    return (-4*a*a*u*u + 12*a*h*n*u*k - 8*n*n*k**3 - 20*g**3*n*u**3
            + 9*g*h*h*n*u**3 + u**6 - 4*(n - u**3)**3) % m


points = {
    (5, 3): (0, 2), (7, 3): (1, 3), (7, 4): (1, 2),
    (7, 5): (0, 1), (7, 6): (0, 1),
    (13, 9): (1, 3), (13, 10): (0, 1),
}

for p in primes_through(100):
    assert exceptions(p) == {n for q, n in points if p == q}
for (p, n), (g, h) in points.items():
    assert (n-1) % p and h % p
    value = test(p, n, 1, g, h)
    assert value % p == 0
    gradient = tuple((test(p, n, *v) - value) // p % p for v in (
        (1 + p, g, h), (1, g + p, h), (1, g, h + p)))
    assert any(gradient)
    print(p, n, g, h, gradient)
