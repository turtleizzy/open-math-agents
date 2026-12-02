"""Check the finite-field certificate used to exclude genus-zero linear ratios."""
from itertools import combinations
import sympy as sp

P = (55956937, -14232281, -55648340, 2)
p = 23
x, y, z = sp.symbols("x y z")
coordinates = (x, y, z)
a = 3*x + 16*y + z
b = 7*x**2 + 4*y**2 - z**2
c = x**3 + y**3 + z**3
quartic = 3*b**2 - 4*a*c


def zero(poly):
    return sp.Poly(poly, *coordinates, modulus=p).is_zero


def certificate():
    assert sum(t**3 for t in P[:3]) == 114*P[3]**3
    assert all((u**3 + v**3) % p for u, v in combinations(P[:3], 2))
    assert zero(a - sum(i**2*v for i, v in zip(P[:3], coordinates)))
    assert zero(b - sum(i*v**2 for i, v in zip(P[:3], coordinates)))
    for unit in coordinates:
        equations = [sp.diff(quartic, v).subs(unit, 1) for v in coordinates]
        variables = [v for v in coordinates if v != unit]
        basis = sp.groebner(equations, *variables, modulus=p)
        assert [f.as_expr() for f in basis.polys] == [1]
    assert zero(quartic.subs(x, 3*y+3*z) + 5*(y**2+6*y*z+11*z**2)**2)
    assert zero(quartic.subs(x, y-z) - 4*(y**2+7*y*z-2*z**2)**2)

    theta_plane = {y: 1, z: -3*x-16}
    assert zero(a.subs(theta_plane))
    theta = sp.Poly(b.subs(theta_plane), x, modulus=p)
    assert theta == sp.Poly(-2*x**2-4*x+1, x, modulus=p)
    assert theta.discriminant() % p != 0
    assert b.subs({x: 1, y: 0, z: -3}) % p != 0
    norms = []
    for ell in (x-3*y-3*z, x-y+z):
        f = sp.Poly(ell.subs(theta_plane), x, modulus=p)
        norm = int(theta.resultant(f))*pow(int(theta.LC()), -1, p) % p
        norms.append(norm)
    assert norms == [17, 12]
    ratio = norms[0]*pow(norms[1], -1, p) % p
    assert ratio == 11 and pow(ratio, (p - 1)//2, p) == p-1
    print("Verified the smooth quartic, its two bitangents, and the nonsquare norm at 23.")


if __name__ == "__main__":
    certificate()
