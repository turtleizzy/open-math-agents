"""Replay the polynomial and Pell-conic calculations behind the integral chords."""

from itertools import combinations
from math import gcd, lcm
import sympy as sp


def cancel(value):
    return sp.factor(value)


def chord(first, second):
    direction = [cancel(b - a) for a, b in zip(first, second)]
    numerator = 3 * sum(a**2 * b for a, b in zip(first, direction))
    denominator = sum(a**3 for a in direction)
    parameter = cancel(numerator / denominator)
    return [cancel(a + parameter * b) for a, b in zip(first, direction)]


def cube_sum(point):
    return cancel(sum(a**3 for a in point))


def denominator(point):
    return cancel(sp.lcm([coordinate.as_numer_denom()[1] for coordinate in point]))


def check_hard_quadratic():
    t = sp.symbols("t")
    level = 3 - 18 * t**2
    cubic = [1 + 48*t**3 - 3*t, 1 - 48*t**3 + 3*t, 1 - 24*t**2]
    quartic = [9*t**4 + 24*t**3 + 18*t**2 - 5,
               -9*t**4 - 24*t**3 - 18*t**2 + 3*t + 4,
               -9*t**3 - 15*t**2 - 3*t + 4]
    ends = [cubic, quartic, [a.subs(t, -t) for a in quartic]]
    third = chord(cubic, quartic)
    common = [third[1], third[0], third[2]]
    marks = [common] + [chord(terminal, common) for terminal in ends]
    for terminal, source in zip(ends, marks[1:]):
        assert all(cancel(a-b) == 0 for a,b in zip(chord(common, source), terminal))
    for point in ends + marks:
        assert cancel(cube_sum(point) - level) == 0
    denominators = [denominator(point) for point in marks]
    assert [sp.degree(f, t) for f in denominators] == [5, 13, 15, 11]
    assert all(sp.gcd(d, cancel(point[0]*d)) == 1
               for d, point in zip(denominators, marks))
    for d,e in combinations(denominators, 2):
        assert sp.gcd(d,e) == 1
        assert gcd(int(d.subs(t,7)), int(e.subs(t,7))) == 1
    assert abs(level.subs(t,7)) == 3*293 and sp.isprime(293)
    print("Four hard-level denominators and three integral chords verified")


def check_original_conic():
    s = sp.symbols("s")
    h = s*s - 1872
    w = (2925-6*s)/h
    v = w-1
    u = 3+s*w
    level = 11232*v**2+40014*v+23925
    e = 81*v**2+117*v+43
    original = list(map(cancel, [
        -(2187*v**4+12393*v**3+20655*v**2+13578*v+3104)/e,
        -(1458*v**3+4941*v**2+4833*v+1457)/e, 27*v**2+114*v+76]))
    endpoint = list(map(cancel, [1-u, 1+u, sp.Integer(-17)]))
    remaining = chord(original, endpoint)
    assert all(cancel(x-y) == 0 for x,y in zip(chord(original,remaining),endpoint))
    for point in (original, endpoint, remaining):
        assert cancel(cube_sum(point)-level) == 0
    nums, dens = zip(*(x.as_numer_denom() for x in remaining))
    assert sp.degree(dens[0],s) == 18 and sp.gcd(dens[0],h) == 1
    assert sp.gcd(nums[0],dens[0]) == 1
    for den in dens[1:]:
        assert sp.degree(cancel(den/(h*dens[0])),s) == 0
    at_seed = [sp.Rational(25,7),sp.Rational(-107,7),sp.Integer(-11)]
    terminal_seed = [sp.Integer(x) for x in (-2,4,-17)]
    residual_seed = chord(at_seed,terminal_seed)
    assert residual_seed == [sp.Rational(-11423,2052),sp.Rational(3727,228),sp.Rational(-21383,1026)]
    assert gcd(7,lcm(*(k.q for k in residual_seed))) == 1
    print("Original Pell-conic chord, degree-18 denominator, and seed verified")


if __name__ == "__main__":
    check_hard_quadratic()
    check_original_conic()
