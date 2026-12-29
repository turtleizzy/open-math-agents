"""Reproduce the compact polynomial certificates in Dec29AGIShort.lean.

Only integer arithmetic is used. Pairs denote x+y*delta with delta^2=-6.
Run the script without arguments for a comparison with the Lean lists.
"""
from functools import reduce
from math import factorial, gcd
from pathlib import Path
import re


def mul(a, b):
    return a[0]*b[0]-6*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def add(*terms):
    return tuple(map(sum, zip(*terms)))


def scale(c, a):
    return c*a[0], c*a[1]


def surface(p, k):
    return sum(x**3 for x in p[:3])-3*k*p[3]**3


def raw(u, v, w, k):
    """Return four unreduced integers at level 3*k for a=(u+v*delta)/w."""
    a = (u, v)
    b = mul(a, mul(a, a))
    d = add((k*w**3, 0), scale(-1, b))
    b2, d2 = mul(b, b), mul(d, d)
    x = scale(6, mul(a, add(mul(d, d2), scale(9, mul(b, d2)),
                            scale(24, mul(b2, d)), scale(24, mul(b, b2)))))
    y = mul(mul((0, 1), a), mul(d, add(d2, scale(-72, b2))))
    z = add(x, scale(-12, mul(a, mul(d, add(d2, scale(12, mul(b, d)),
                                            scale(24, b2))))))
    den = scale(6*w, mul(b, add(d2, scale(24, b2))))
    reals, imags = zip(add(x, y), add(x, scale(-1, y)), z, den)
    f = surface(imags, k)
    g = sum(i*i*j for i, j in zip(imags[:3], reals[:3]))-3*k*imags[3]**2*reals[3]
    res = [f*j-3*g*i for i, j in zip(imags, reals)]
    assert surface(res, k) == 0
    return res


rows = {"Odd": (2, 1, 2, 1, 6), "Even": (2, 1, 2, -2, 6),
        "Four": (-2, 1, 1, 4, 24), "Eight": (-2, 1, 1, -8, 24)}


def chart(u, v, w, r, m):
    """Interpolate a degree at most 12 integer row by finite differences."""
    samples = [raw(u, v, w, r+m*i) for i in range(13)]
    coeffs = [[0]*13 for _ in range(4)]
    basis = [1]
    for j in range(13):
        for i, value in enumerate(samples[0]):
            a, b = divmod(value, factorial(j))
            assert b == 0
            for h, c in enumerate(basis):
                coeffs[i][h] += a*c
        samples = [[b-a for a, b in zip(x, y)] for x, y in zip(samples, samples[1:])]
        basis = [b-j*a for a, b in zip(basis+[0], [0]+basis)]
    content = reduce(gcd, sum(coeffs, []))
    assert coeffs[2][-1] == coeffs[3][-1] == 0
    return [[c//content for c in p[:h]] for p, h in zip(coeffs, [13, 13, 12, 12])]


def main():
    lean = Path(__file__).with_suffix(".lean").read_text()
    for name, params in rows.items():
        four = chart(*params)
        for label, poly in zip("xyzd", four):
            pattern = rf"def {label}{name} : List ℤ := \[([^\]]+)\]"
            actual = re.search(pattern, lean).group(1)
            assert poly == [int(x) for x in actual.split(",")]
        print(name, "coefficient masses", [sum(map(abs, p)) for p in four])


if __name__ == "__main__":
    main()
