"""Exact finite data for integral local solubility and ambient Brauer values.

The argument for the remaining infinitely many primes is given in
ramified_shift_114.md. Run with Python 3 and SymPy.
"""
from fractions import Fraction
from math import isqrt

from sympy import factorint, primerange, resultant, symbols

N = 114
D = -394
SHIFT = 5

# For every bad prime and every prime below the genus-four Weil threshold,
# this value of w makes both square roots integral in Q_p.
WITNESSES = {
    2: 14, 3: 10, 5: 0, 7: 4, 11: 2, 13: 9, 17: 5, 19: 4, 23: 3,
    29: 0, 31: 3, 37: 5, 41: 3, 43: 1, 47: 4, 53: 4, 59: 2, 61: 11,
    67: 1, 71: 2, 197: 755, 2011: 2, 4507: 7, 6661: 0, 273047: 1,
    1593963504407: 6,
}


def profile(value, prime):
    """Return the valuation and residue of the unit in Q_p."""
    assert value
    a, b = value.numerator, value.denominator
    exponent = 0
    while a % prime == 0:
        a //= prime
        exponent += 1
    while b % prime == 0:
        b //= prime
        exponent -= 1
    modulus = 8 if prime == 2 else prime
    return exponent, (a * pow(b, -1, modulus)) % modulus


RATIONAL_WITNESSES = {
    2: 1, 3: 16, 5: 1, 7: 2, 11: 1, 13: 5, 17: 2, 19: 0, 23: 2,
    29: 2, 31: 2, 37: 8, 41: 10, 43: 11, 47: 0, 53: 0, 59: 0,
    61: 1, 67: 5, 71: 4, 7687: 9, 8291: 14,
}


def verify_local_fiber(d, shift, witnesses, real_w):
    w = symbols('w')
    first = 4 * N - 4 * w**3 - 27 * d**3
    second = 4 * (w + shift * d)**3 - 4 * N - d**3
    bad_integer = 6 * d * (4*N - 27*d**3) * (4*N + d**3) * resultant(first, second, w)
    bad = set(factorint(abs(bad_integer)))
    primes = set(primerange(2, 73)) | bad
    assert primes == set(witnesses)
    for q, w0 in witnesses.items():
        squares = [Fraction(4*(N-w0**3) - 27*d**3, d),
                   Fraction(4*((w0+shift*d)**3-N) - d**3, 3*d)]
        for square in squares:
            e, unit = profile(square, q)
            assert e >= 0 and e % 2 == 0
            if q == 2:
                assert unit == 1 and (e == 0) == bool(d % 2)
            else:
                assert pow(unit, (q-1)//2, q) == 1
        if q == 3:
            assert profile(squares[0], q)[0] == 0  # 3 does not divide u.
            assert w0 % 3 == 1                     # opposite to 114/3 mod 3.
    # An explicit real point follows by choosing a value where both squares
    # are strictly positive. It is independent of the choice of p-adic points.
    assert first.subs(w, real_w) / d > 0
    assert second.subs(w, real_w) / (3 * d) > 0
    print(f'Checked {len(primes)} local square pairs and the real place at d={d}, shift={shift}.')


def verify_integers():
    # The integer test is also verified directly in RamifiedShift114.lean.
    integers = [j for j in range(5, 1975) if (j**3-N) % D == 0]
    assert integers == [164, 558, 952, 1346, 1740]
    for j in integers:
        square = 4*(N-j**3)//D - 27*D**2
        assert square < 0 or isqrt(square)**2 != square
    print('Checked all five integer candidates at d=−394.')


def verify_brauer_pairs():
    p, root = 19, 7
    assert (root**2+root+1) % p == 0
    # Tuples are (d,w,u,X) with old pair (u+3d,6d-u)/3, new pair (X,-d-X).
    pairs = {(1, 7): (1,16,6,8), (1,11): (1,16,6,10),
             (7, 1): (1,2,14,0), (7,7): (1,1,15,17), (7,11): (1,1,15,1),
             (11,1): (1,2,8,0), (11,7): (1,1,7,17), (11,11): (1,1,7,1)}
    for (old_value, new_value), (d, w, u, x) in pairs.items():
        y = -d-x
        assert (w**3 + d*(u**2 - 3*d*u + 9*d**2) - N) % p == 0
        assert (x**3+y**3+(w+5*d)**3 - N) % p == 0
        assert d*(2*u-3*d)*(x-y) % p  # Hensel with d,w fixed
        for (a,b), value in [((u+3*d,6*d-u),old_value), ((x,y),new_value)]:
            f = (a+root*b)*pow(a+b,-1,p) % p
            assert pow(f, 6, p) == value
    # At d=114,w=0 both denominators have p-adic valuation one. After
    # dividing the equations by d, u=1 and X=5 are simple roots modulo 19.
    d, old_u, new_x = N, 1, 5
    assert (old_u**2-3*d*old_u+9*d**2-1) % p == 0 and (2*old_u-3*d) % p
    assert (124*d**2-3*new_x**2-3*d*new_x-1) % p == 0 and (6*new_x+3*d) % p
    # The tame residue is -114 times the symbol function in both cases.
    old_tame = (-old_u*(1-root)*pow(9,-1,p)) % p
    new_tame = new_x*(1-root) % p
    assert (old_tame,new_tame) == (7,8)
    assert pow(old_tame,6,p) == pow(new_tame,6,p) == 1
    assert set(pairs) | {(1,1)} == {(a,b) for a in (1,7,11) for b in (1,7,11)}
    print('Checked all nine pairs of ambient cubic character values at 19.')


if __name__ == '__main__':
    verify_local_fiber(D, SHIFT, WITNESSES, 1200)
    verify_local_fiber(-1, 8, RATIONAL_WITNESSES, 7)
    verify_integers()
    verify_brauer_pairs()
