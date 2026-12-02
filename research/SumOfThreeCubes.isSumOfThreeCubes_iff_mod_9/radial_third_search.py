"""Enumerate all radial thirds cancelling a single nonidentity prime into a given cofactor."""

import argparse
from fractions import Fraction
from math import gcd, lcm

from sympy import divisors, factorint, integer_nthroot


def square_root_divisor(value):
    """Largest positive k such that k squared divides the nonzero integer."""
    result = 1
    for prime, exponent in factorint(abs(value)).items():
        result *= int(prime) ** (exponent // 2)
    return result


def cube_root(value):
    root, exact = integer_nthroot(abs(value), 3)
    return (-root if value < 0 else root) if exact else None


def reduced_tuple(point):
    denominator = lcm(*(v.denominator for v in point))
    return tuple(int(v * denominator) for v in point), denominator


def cancelling_thirds(target, cofactor=1):
    """Return one representative per x,y swap, with p prime to 6*n*Q.

    A row (p, e, old, new) has old = [3]new on its radial plane.
    Both triples represent target, den(new) divides cofactor, and
    den(cofactor * old) is exactly p**e with nonidentity boundary reduction.
    """
    if not target or cofactor <= 0:
        raise ValueError("target must be nonzero and cofactor must be positive")
    scaled = target * cofactor**3
    for absolute_d in divisors(square_root_divisor(4 * scaled**3)):
        for d in (absolute_d, -absolute_d):
            sw_squared = scaled - d
            if not sw_squared:
                continue
            for w in divisors(square_root_divisor(sw_squared)):
                s = sw_squared // w**2
                if (s - w) % 2:
                    continue
                four_z_cubed = scaled + 3 * d - s**3
                if four_z_cubed % 4:
                    continue
                z = cube_root(four_z_cubed // 4)
                if z is None:
                    continue
                x, y = (s + w) // 2, (s - w) // 2
                assert x**3 + y**3 + z**3 == scaled

                ratio = Fraction(d, scaled)
                cubic = 1 + 3 * ratio - ratio**3
                if not cubic:
                    continue
                u = 3 * ratio**2 / cubic
                v = (2 * ratio + 1) * (ratio**3 + 6 * ratio + 2) / (3 * ratio * cubic)
                transformed = ((s * u + w * v) / 2, (s * u - w * v) / 2, z * u)
                assert sum(c**3 for c in transformed) == scaled
                nums, den = reduced_tuple(transformed)
                factors = factorint(den)
                if len(factors) != 1:
                    continue
                p, e = next(iter(factors.items()))
                if gcd(6 * target * cofactor, p) != 1:
                    continue
                if not ((nums[0] + nums[1]) % p or nums[2] % p):
                    continue
                old = reduced_tuple(tuple(c / cofactor for c in transformed))
                new = reduced_tuple(tuple(Fraction(c, cofactor) for c in (x, y, z)))
                yield int(p), int(e), old, new


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("--cofactor", type=int, default=1)
    args = parser.parse_args()
    for p, e, old, new in cancelling_thirds(args.target, args.cofactor):
        print(f"p={p} e={e} old={old} third={new}")
