"""Compute an integral ordinary chord from split cubic data on a mixed slice."""

import argparse
from fractions import Fraction
from math import gcd, isqrt, lcm


def signed_divisors(n):
    for k in range(1, isqrt(abs(n)) + 1):
        if n % k == 0:
            yield k
            yield -k
            if k * k != abs(n):
                yield abs(n) // k
                yield -(abs(n) // k)


def cubic_sum(mark):
    return sum(x ** 3 for x in mark)


def denominator(mark):
    return lcm(*(x.denominator for x in mark))


def chord(p, q):
    delta = tuple(y - x for x, y in zip(p, q))
    cubic = cubic_sum(delta)
    if not cubic:
        return None
    parameter = 3 * sum(x * x * h for x, h in zip(p, delta)) / cubic
    if parameter in (0, 1):
        return None
    return tuple(x + parameter * h for x, h in zip(p, delta))


def certificates(n, m, supplied=None):
    residual = n - m ** 3
    if m == 0 or residual == 0:
        return
    if supplied is not None and cubic_sum(supplied) != n:
        raise ValueError("the supplied coordinates have a different cube sum")
    for r in signed_divisors(residual):
        delta = r * r - 4 * (residual // r)
        if delta <= 0 or isqrt(delta) ** 2 != delta:
            continue
        gap = isqrt(delta)
        if (gap - r) % 2:
            continue
        s, w = (gap - r) // 2, (-gap - r) // 2
        d, remainder = divmod(r * r - s * w, 3)
        if remainder or not d:
            continue
        e = r * d - m ** 3
        if not e or (r * gap ** 2) % (3 * m ** 2) or (r * gap ** 3) % (9 * m ** 3):
            continue
        vandermonde = (r - s) * (r - w) * gap
        x = Fraction(9 * residual - vandermonde, 18 * d)
        y = Fraction(9 * residual + vandermonde, 18 * d)
        p = x, y, Fraction(m)
        if supplied is not None:
            if p != supplied and (y, x, Fraction(m)) != supplied:
                continue
            p = supplied
            x, y, _ = p
        q = (r * (d * y + m ** 3) / e, r * (d * x + m ** 3) / e,
             Fraction(-m * (r * d + n), e))
        dp, dq = denominator(p), denominator(q)
        if min(dp, dq) == 1 or gcd(dp, dq) != 1:
            continue
        result = chord(p, q)
        if result is None:
            continue
        if denominator(result) != 1 or not all(cubic_sum(k) == n for k in (p, q, result)):
            raise ArithmeticError("the exact chord did not verify")
        yield (r, s, w), p, q, result


def display(triple):
    return "(" + ", ".join(map(str, triple)) + ")"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("coordinate", type=int)
    parser.add_argument("--first", metavar="X,Y", help="first two rational coordinates, separated by a comma")
    args = parser.parse_args()
    supplied = None
    if args.first is not None:
        parts = args.first.split(",")
        if len(parts) != 2:
            parser.error("--first needs two comma-separated rational coordinates")
        supplied = (Fraction(parts[0]), Fraction(parts[1]), Fraction(args.coordinate))
    found = False
    for roots, p, q, result in certificates(args.target, args.coordinate, supplied):
        found = True
        print(f"Roots {display(roots)}, denominators {denominator(p)}, {denominator(q)}")
        print(f"P = {display(p)}\nQ = {display(q)}\nP*Q = {display(result)}")
    if not found:
        print("This split-cubic test found no ordinary chord with two coprime nonintegral inputs.")
