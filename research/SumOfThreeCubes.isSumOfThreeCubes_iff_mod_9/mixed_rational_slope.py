"""Enumerate integral chord endpoints with a prescribed mixed coordinate.

The target n, coordinate m and residual n-m³ must satisfy m(n-m³) ≠ 0.
Signs of the slope exchange the first two output coordinates. The program
lists the nonnegative slope in each such pair and checks all arithmetic
over the rationals.
"""

import argparse
from fractions import Fraction
from math import gcd

from mixed_slice_chord import chord, cubic_sum, denominator, display, signed_divisors


def positive_cube_root(value):
    if value <= 0:
        return None
    low = 1
    high = 1 << ((value.bit_length() + 2) // 3)
    while low < high:
        middle = (low + high) // 2
        if middle ** 3 < value:
            low = middle + 1
        else:
            high = middle
    return low if low ** 3 == value else None


def endpoints(n, m):
    residual = n - m ** 3
    if not m or not residual:
        raise ValueError("the mixed coordinate and its residual must be nonzero")
    for scale in signed_divisors(4 * residual):
        product = 4 * residual // scale
        for left in signed_divisors(product):
            right = product // left
            denominator_cube, rem = divmod(left + right, 2 * scale)
            if rem:
                continue
            b = positive_cube_root(denominator_cube)
            if b is None:
                continue
            a, rem = divmod(right - left, 6 * m)
            if rem or a < 0 or gcd(a, b) != 1:
                continue
            difference, rem = divmod(-3 * a * (m - 2 * scale * a ** 2), b)
            pair_sum = b ** 2 * scale
            if rem or (pair_sum + difference) % 2:
                continue
            x = (pair_sum + difference) // 2
            result = x, pair_sum - x, m - 3 * scale * a ** 2
            if cubic_sum(result) != n:
                raise ArithmeticError("the endpoint failed its cube identity")
            yield Fraction(a, b), result


def inputs(m, slope, endpoint):
    pair_sum = endpoint[0] + endpoint[1]
    gap = 3 * m * slope
    s = (-pair_sum + gap) / 2
    w = (-pair_sum - gap) / 2
    norm = (pair_sum ** 2 - s * w) / 3
    residual = pair_sum * s * w
    second_den = pair_sum * norm - m ** 3
    if not norm or not second_den:
        return None
    vandermonde = (pair_sum - s) * (pair_sum - w) * gap
    p = ((9 * residual - vandermonde) / (18 * norm),
         (9 * residual + vandermonde) / (18 * norm), Fraction(m))
    q = (pair_sum * (norm * p[1] + m ** 3) / second_den,
         pair_sum * (norm * p[0] + m ** 3) / second_den,
         -m * (pair_sum * norm + residual + m ** 3) / second_den)
    level = cubic_sum(endpoint)
    if cubic_sum(p) != level or cubic_sum(q) != level:
        raise ArithmeticError("a reconstructed input failed its cube identity")
    third = chord(p, q)
    if third is None:
        return None
    if third != endpoint:
        raise ArithmeticError("the third intersection disagrees with the endpoint")
    return p, q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("coordinate", type=int)
    args = parser.parse_args()
    if args.coordinate == 0 or args.coordinate ** 3 == args.target:
        parser.error("this chart requires m and n-m³ to be nonzero")
    found = False
    for slope, endpoint in endpoints(args.target, args.coordinate):
        found = True
        print(f"Slope {slope}, endpoint {display(endpoint)}")
        pair = inputs(args.coordinate, slope, endpoint)
        if pair is None:
            print("The companion construction degenerates at this endpoint.")
        else:
            p, q = pair
            print(f"P = {display(p)}, denominator {denominator(p)}")
            print(f"Q = {display(q)}, denominator {denominator(q)}")
    if not found:
        print("No rational slope gives an integral endpoint on this prescribed mixed slice.")


if __name__ == "__main__":
    main()
