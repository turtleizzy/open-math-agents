"""Necessary first-break data if -m <= 19. See Dec27IDWeights.md."""
from fractions import Fraction
from math import gcd


def survivors():
    for p in range(1, 15):
        for q in range(1, 17):
            if gcd(p, q) > 1 or 6*p <= 5*q:
                continue
            w = Fraction(p, q)
            for ell in range(3, 19, 3):
                for u in range(3, 16, 3):
                    b = ell*w - u
                    if not Fraction(1, 2) < b < w:
                        continue
                    D = 3*(w - b)
                    H = 6*b - 3
                    if D < 3 and D <= 1 + 2*H/3:
                        continue
                    for i in range(1, (17-u)//p + 1):
                        for j in range(1, 19//p + 1):
                            if q*(j-i) % 3:
                                continue
                            if b < Fraction(3, 2) and (j-i) % 3:
                                continue
                            if i == j == 1 and q % 3 and D != 3:
                                continue
                            if D == 3 and H >= 3 and i < j:
                                continue
                            yield p, q, ell, u, i, j


if __name__ == "__main__":
    for p, q, ell, u, i, j in survivors():
        w = Fraction(p, q)
        b = ell*w - u
        N = max(j*p, u+i*p+2)
        assert N >= 13 and i == j
        bound = w - (b-Fraction(1, 2))/ell
        assert bound > 1
        assert not any(bound < Fraction(r, s) < w
                       for r in range(1, 7) for s in range(1, 7))
        print(p, q, ell, u, i, j, N, bound)
