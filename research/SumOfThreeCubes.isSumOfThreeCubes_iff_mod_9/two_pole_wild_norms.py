"""Exact residue computations for Q_3(zeta_3)(cuberoot(114))."""

from fractions import Fraction
from itertools import product


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, n):
    return a[0] * n, a[1] * n


def mul(a, b):
    """Coordinates in the basis 1, zeta with zeta² + zeta + 1 = 0."""
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]


def divide(a, b):
    norm = b[0] ** 2 - b[0] * b[1] + b[1] ** 2
    return scale(mul(a, (b[0] - b[1], -b[1])), Fraction(1, norm))


def power(a, n):
    if n < 0:
        return power(divide((1, 0), a), -n)
    result = (1, 0)
    while n:
        if n % 2:
            result = mul(result, a)
        a = mul(a, a)
        n //= 2
    return result


def residue(a):
    return tuple(q.numerator * pow(q.denominator, -1, 9) % 9 for q in map(Fraction, a))


def val3(a):
    a = Fraction(a)
    assert a != 0
    i, j = a.numerator, a.denominator
    result = 0
    while i % 3 == 0:
        result += 1
        i //= 3
    while j % 3 == 0:
        result -= 1
        j //= 3
    return result


def val(a):
    """Valuation normalized by val(1-zeta)=1."""
    return val3(a[0] ** 2 - a[0] * a[1] + a[1] ** 2)


theta_cube = (Fraction(-1, 38), Fraction(-2, 38))
unit_cubes = {residue(power(a, 3)) for a in product(range(9), repeat=2) if sum(a) % 3}
assert unit_cubes == {(1, 0), (8, 0)}
norm_units = set()

# Divide a + b*theta + c*theta² by its unit constant coefficient. Varying b,c
# by multiples of 3 changes its norm by a multiple of 9.
for b, c in product(product(range(3), repeat=2), repeat=2):
    unit = (1, 0)
    for term in (mul(theta_cube, power(b, 3)), mul(power(theta_cube, 2), power(c, 3)),
                 scale(mul(theta_cube, mul(b, c)), -3)):
        unit = add(unit, term)
    norm_units.update(residue(mul(unit, cube)) for cube in unit_cubes)
assert len(norm_units) == 18


def norm_test(a):
    v = val(a)
    return v, residue(divide(a, power(theta_cube, v)))


roots = [(1, 0), (0, 1), (-1, -1)]
forms = [(i, j, rho) for i, j in [(0, 1), (0, 2), (1, 2)] for rho in roots]


def form(lin, point):
    i, j, rho = lin
    return add(point[i], mul(rho, point[j]))


def regular_values(point):
    m = form((0, 2, (1, 0)), point)
    return [divide(power(m, 2), mul(form(forms[1], point), form(forms[2], point)))] + [
        divide(form(lin, point), m) for lin in forms[1:]]


def check_slope():
    # The genuine alpha is (1+2*zeta)*sqrt(-11)/12 using the 3-adic root
    # congruent to 274 mod 3^6. Root errors have val >= 11.
    assert val3(274**2 + 11) == 6
    alpha = scale((1, 2), Fraction(274, 12))
    a = scale(add((1, 0), alpha), Fraction(1, 2))
    b = add((1, 0), scale(a, -1))
    t = (Fraction(-3, 4), 0)
    P = [a, b, t]
    Q = [b, a, t]
    assert max(val(form(lin, point)) for point in (P, Q) for lin in forms) <= 6
    # Even the loose absolute error val >= 11 suffices to fix every relative
    # unit modulo (1-zeta)^4=(9), after dividing by the appropriate valuation.
    output = [norm_test(divide(form(lin, P), form(lin, Q))) for lin in forms]
    assert output == [(0,(1,0)), (-6,(8,0)), (6,(8,0)), (0,(7,4)), (0,(7,4)),
                      (0,(7,4)), (0,(3,5)), (0,(3,5)), (0,(3,5))]
    assert all(unit in norm_units for v, unit in output)


def check_integral():
    origin = regular_values([(1, 0), (-1, 0), (0, 0)])
    passing = []
    for x, y, z in product((2, 5, 8), repeat=3):
        if (x**3 + y**3 + z**3 - 114) % 27:
            continue
        point = [(x, 0), (y, 0), (z, 0)]
        assert all(val(form(lin, point)) == 0 for lin in forms)
        tests = [norm_test(divide(a, b)) for a, b in zip(regular_values(point), origin)]
        if all(unit in norm_units for v, unit in tests):
            passing.append((x, y, z))
    assert passing == [(2, 2, 5), (5, 5, 8), (8, 8, 2)]


if __name__ == "__main__":
    check_slope()
    check_integral()
    print("Verified the wild cubic norm test at slope -3/4 and all integral residues mod 9.")
