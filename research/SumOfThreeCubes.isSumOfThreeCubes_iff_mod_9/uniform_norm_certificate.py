"""Reproduce the exact elimination used for primitive Eisenstein norm fibers."""

from sympy import Poly, QQ, discriminant, expand, factorint, resultant, subresultants, symbols


def main():
    h, n = symbols("h n")
    b = h + 1
    a = (h**3 - n) / 3
    A = 2*a + h**2 + h + 1
    X = expand(9*(a**3 - 3*a*A**2 + A**3 + n*(b**3 - 3*b + 1)
                  + n**2 - 3*n*(a*b - A)))
    Y = expand(9*(3*a**2*A - 3*a*A**2 + n*(3*b**2 - 3*b)
                  - 3*n*(a + A*b - A)))
    R = 19683*n**6 - 39366*n**5 + 4374*n**4 - 2916*n**3 - 891*n**2 - 54*n - 1
    D = 27*n**2 - 18*n - 1
    C = 729*n**4 - 243*n**3 + 513*n**2 + 36*n + 1
    assert Poly(X, h).LC() == -1
    assert Poly(Y, h).LC() == -2
    assert expand(resultant(X, Y, h) - 3**18*R) == 0
    assert expand(subresultants(X, Y, h)[-2] + 3**16*(2*D**2*h + C)) == 0
    assert abs(resultant(R, D, n)) == 3**24
    assert factorint(abs(discriminant(R, n))) == {2: 6, 3: 63, 19: 1}
    for p in (2, 3, 5, 7):
        assert all(R.subs(n, v) % p for v in range(p))
    for m in range(7):
        residuals = set()
        for h0 in range(7):
            a0 = ((h0**3-m)*pow(3, -1, 7)) % 7
            A0 = 2*a0 + h0**2 + h0 + 1
            t0 = a0**2-a0*A0+A0**2+m*(2*h0+1)
            residuals.add((t0**3 + m) % 7)
        assert residuals.intersection({1, 2, 5, 6})
    assert Poly(R.subs(n, h+9), h, domain=QQ).all_coeffs() == [
        abs(c) for c in Poly(R.subs(n, h+9), h).all_coeffs()
    ]
    assert all(c > 0 for c in Poly(R.subs(n, -h-9), h).all_coeffs())
    assert all(R.subs(n, v) != 0 for v in (-1, 1))
    print("Verified both subresultants, their nondegeneracy, and the local checks.")


if __name__ == "__main__":
    main()
